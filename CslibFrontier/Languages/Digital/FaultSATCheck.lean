/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.List.SortBy
public import CslibFrontier.Languages.Digital.FaultSAT
public import CslibFrontier.Languages.Digital.Lanes
public import CslibFrontier.Logics.Propositional.CNF.LRATSegment
import CslibFrontier.Foundations.Data.List.OfFnGetD

/-!
# Fault certificates on large netlists

`Cslib.Digital.Netlist.faultDetected_of_checkLRATKernel` checks an LRAT certificate against the
whole formula `Cslib.Digital.Netlist.faultCNF`, which the kernel builds from the netlist: for each
signal and cycle it reads the gate and the flip-flop input with `List.getD`, filters the whole list
of allowed faults, and the silence clauses evaluate the fault-free run through the step map's
functions. On a netlist of thousands of signals the kernel runs out of memory building it. This
module checks certificates against a part of the formula instead, built by lookup.

**Parts.** A part (`Cslib.Digital.Netlist.FaultCNFPart`), chosen by an untrusted generator, names
the nodes `(t, j)` (signal `j` at cycle `t`) whose clauses it keeps, and how many allowed faults,
from the first, its counter clauses read. Its formula (`Cslib.Digital.Netlist.faultCNFOn`) has the
clauses of its nodes, the silence clauses and those counter clauses; when the part is valid (its
nodes are signals at cycles below the horizon, and it counts at most the allowed faults), every
clause of it is a clause of `faultCNF` (`Cslib.Digital.Netlist.mem_faultCNF_of_mem_faultCNFOn`). A
subset of an unsatisfiable formula's clauses that is unsatisfiable is all a certificate needs, so a
certificate for a part proves detection
(`Cslib.Digital.Netlist.faultDetected_of_checkLRATKernel_on`). A generator keeps, for instance, the
nodes in the cone of the observed signals and the alert over the window, and orders the allowed
faults so that those at these nodes come first.

**Construction by lookup.** The clauses of each node are built as
`Cslib.Digital.Netlist.nodeClauses` writes them (`Cslib.Digital.Netlist.nodeClausesFast_eq`), with

* the gates and the flip-flop inputs read by position from `List.IndexTree`s, and the allowed
  faults at a signal and cycle from a table keyed by both (`Cslib.Digital.Buckets`: the entries
  sorted into the leaves of a perfect binary tree by bits of their keys, so that a lookup follows
  the bits of the key, and filters the entries of one leaf);
* the inputs, the initial state and the fault-free values in the silence clauses read from bits of
  numbers: the fault-free run simulated in one lane of `Cslib.Digital.Netlist.stepLanes`
  (`Cslib.Digital.Netlist.testBit_valueBits`).

No bound on the cost of the construction is proved here.

**Certificates in segments.** One certificate checked in one declaration is bounded by the
kernel's memory, which grows with the work of the whole check. A certificate can instead be checked
in segments (`Cslib.Logic.PL.CNF.checkSegment`), one declaration each, starting from facts that
the formula entails listed clauses of a part, checked a few nodes per declaration
(`Cslib.Digital.Netlist.entails_faultCNF_of_part`); a segment reaching the empty clause proves
detection (`Cslib.Digital.Netlist.faultDetected_of_entails`).

## Main definitions

* `Cslib.Digital.Buckets`.
* `Cslib.Digital.Netlist.valueBits`: the packed fault-free values.
* `Cslib.Digital.Netlist.FaultCNFPart`, `Cslib.Digital.Netlist.faultCNFOn`.

## Main results

* `Cslib.Digital.Netlist.testBit_valueBits`: the packed values are the fault-free values.
* `Cslib.Digital.Netlist.mem_faultCNF_of_mem_faultCNFOn`: a valid part is part of the formula.
* `Cslib.Digital.Netlist.faultDetected_of_checkLRATKernel_on`: an accepted certificate for a valid
  part proves that `k` faults are detected.
* `Cslib.Digital.Netlist.entails_faultCNF_of_part`,
  `Cslib.Digital.Netlist.faultDetected_of_entails`: the same with a certificate checked in
  segments.
-/

@[expose] public section

namespace Cslib.Digital

open Cslib.Logic.PL

/-- **Buckets**: the entries of a list sorted into the leaves of a perfect binary tree by bits of a
key, so that the entries with a given key are found by following the bits of the key down the
tree, in as many steps as the tree is deep. -/
inductive Buckets (β : Type*) where
  /-- A bucket: the entries whose keys have the bits of the path to it. -/
  | leaf (entries : List β)
  /-- The entries whose key has the bit `0`, and those with the bit `1`, at this depth. -/
  | node (zero one : Buckets β)

namespace Buckets

variable {β : Type*}

/-- Sort the entries `l` by the bits `s`, `s + 1`, …, `s + d - 1` of their keys, keeping their
order in each bucket. -/
def build (key : β → ℕ) : ℕ → ℕ → List β → Buckets β
  | 0, _, l => leaf l
  | d + 1, s, l => node (build key d (s + 1) (l.filter fun b => !(key b).testBit s))
      (build key d (s + 1) (l.filter fun b => (key b).testBit s))

/-- The bucket of the key `k`, whose path starts at bit `s` of `k`. -/
def get : Buckets β → ℕ → ℕ → List β
  | leaf l, _, _ => l
  | node z o, s, k => if k.testBit s then o.get (s + 1) k else z.get (s + 1) k

/-- **The bucket of a key** holds the entries whose keys agree with it on the bits sorted by. -/
theorem get_build (key : β → ℕ) (k : ℕ) : ∀ (d s : ℕ) (l : List β),
    (build key d s l).get s k =
      l.filter fun b => (List.range' s d).all fun i => (key b).testBit i == k.testBit i
  | 0, s, l => by simp [build, get]
  | d + 1, s, l => by
    simp only [build, get, List.range'_succ, List.all_cons]
    split_ifs with hk <;> rw [get_build key k d (s + 1), List.filter_filter] <;> congr 1 <;>
      funext b <;> cases (key b).testBit s <;> simp_all

/-- **Exact lookup**: filtering the bucket of `k` by a test that implies the key `k` gives the
entries of the whole list that pass the test. -/
theorem filter_get_build (key : β → ℕ) (k d : ℕ) (l : List β) {p : β → Bool}
    (hp : ∀ b ∈ l, p b = true → key b = k) :
    ((build key d 0 l).get 0 k).filter p = l.filter p := by
  rw [get_build, List.filter_filter]
  refine List.filter_congr fun b hb => ?_
  cases h : p b
  · rfl
  · simp [hp b hb h]

end Buckets

namespace Netlist

/-! ### Packed fault-free runs -/

section Lanes

variable (N : Netlist)

/-- The bits `u` as a number: bit `i` is `u i`. -/
def packBits {n : ℕ} (u : BitString n) : ℕ :=
  packWords 1 (List.ofFn fun i => laneWord 1 fun _ => u i)

/-- The bits of `packBits u` are `u`. -/
theorem laneBits_packBits {n : ℕ} (u : BitString n) : laneBits 1 (packBits u) 0 = u :=
  laneBits_packWords (f := fun _ => u) Nat.one_pos

/-- Bit `i < n` of `packBits u` is `u i`. -/
theorem testBit_packBits {n : ℕ} (u : BitString n) (i : Fin n) : (packBits u).testBit i = u i := by
  simpa [laneBits] using congrFun (laneBits_packBits u) i

/-- **The packed fault-free state** at each cycle, simulated in one lane. -/
def runBits (us : ℕ → BitString N.inputs) (x : BitString N.regs) : ℕ → ℕ
  | 0 => packBits x
  | t + 1 => N.stepLanes 1 (packBits (us t)) (runBits us x t)

/-- **The packed fault-free values** of the signals at cycle `t`: bit `j` is signal `j`. -/
def valueBits (us : ℕ → BitString N.inputs) (x : BitString N.regs) (t : ℕ) : ℕ :=
  N.signalLanes 1 (packBits (us t)) (N.runBits us x t)

variable {N}

/-- The packed state is the run. -/
theorem laneBits_runBits (us : ℕ → BitString N.inputs) (x : BitString N.regs) (t : ℕ) :
    laneBits 1 (N.runBits us x t) 0 = N.run us x t := by
  induction t with
  | zero => exact laneBits_packBits x
  | succ t ih => rw [runBits, laneBits_stepLanes Nat.one_pos, ih, laneBits_packBits]; rfl

/-- **The packed values are the fault-free values.** -/
theorem testBit_valueBits (us : ℕ → BitString N.inputs) (x : BitString N.regs) (t j : ℕ) :
    (N.valueBits us x t).testBit j = N.value us x t j := by
  have := testBit_signalLanes (N := N) Nat.one_pos (packBits (us t)) (N.runBits us x t) j
  rw [one_mul, add_zero, laneBits_packBits, laneBits_runBits] at this
  exact this

end Lanes

/-! ### The formula on chosen nodes -/

variable (N : Netlist) (P : FaultSpec) (us : ℕ → BitString N.inputs) (x : BitString N.regs)
  (k : ℕ)

/-- The table of the gates, by position. -/
def gateTable : List.IndexTree (Op × List ℕ) := .ofList N.gates

/-- The table of the flip-flop inputs, by position. -/
def nextTable : List.IndexTree ℕ := .ofList N.next

/-- The key of signal `j` at cycle `t` in the table of allowed faults. -/
def faultKey (t j : ℕ) : ℕ := j + t * N.signalCount

/-- The table of the allowed faults with their indices, by signal and cycle. -/
def faultTable : Buckets (Fault × ℕ) :=
  Buckets.build (fun p => N.faultKey p.1.cycle p.1.loc) P.allowed.length.log2 0 P.allowed.zipIdx

/-- **The node of signal `j` at cycle `t`, by lookup**: `Cslib.Digital.Netlist.node` with the
inputs and the initial state read from their packed bits, and the flip-flop inputs and the gates
from their tables. -/
def nodeFast (t j : ℕ) : List ℕ × (List Bool → Bool) :=
  N.nodeWith P t j (packBits (us t)).testBit (packBits x).testBit
    (fun i => (N.nextTable.get? i).getD 0) (fun i => (N.gateTable.get? i).getD (.not, []))

/-- The clauses of signal `j` at cycle `t`, by lookup. -/
def nodeClausesFast (t j : ℕ) : CNF ℕ :=
  N.nodeClausesWith P t j (N.nodeFast P us x t j)
    (((N.faultTable P).get 0 (N.faultKey t j)).filter fun p => p.1.loc == j && p.1.cycle == t)

/-- The silence clauses, with the fault-free values read from the packed run. -/
def silenceClausesFast : CNF ℕ :=
  N.silenceClausesWith P fun t j => (N.valueBits us x t).testBit j

/-- **A part of the fault formula**, chosen by an untrusted generator: the nodes `(t, j)` (signal
`j` at cycle `t`) whose clauses it keeps, and the number of allowed faults, from the first, that its
counter clauses read. -/
structure FaultCNFPart where
  /-- The nodes `(t, j)` whose clauses are kept, in order. -/
  nodes : List (ℕ × ℕ)
  /-- The allowed faults read by the counter clauses: the first `counted`. -/
  counted : ℕ

/-- **The formula of a part**: the clauses of `Cslib.Digital.Netlist.faultCNF` of its nodes, built
by lookup, the silence clauses, and the counter clauses of its first `counted` allowed faults. -/
def faultCNFOn (D : FaultCNFPart) : CNF ℕ :=
  [(0, false)] ::
    ((D.nodes.flatMap fun p => N.nodeClausesFast P us x p.1 p.2) ++ N.silenceClausesFast P us x ++
      N.counterClausesUpTo P k D.counted)

/-- A part is valid when its nodes are signals of the netlist at cycles below the horizon, and it
counts at most the allowed faults. -/
def FaultCNFPart.valid (D : FaultCNFPart) : Bool :=
  decide (D.counted ≤ P.allowed.length) &&
    D.nodes.all fun p => decide (p.1 < P.horizon) && decide (p.2 < N.signalCount)

/-! ### Soundness -/

variable {N P us x k}

/-- The node by lookup is the node. -/
theorem nodeFast_eq {t j : ℕ} : N.nodeFast P us x t j = N.node P us x t j := by
  have hn (i : ℕ) : (N.nextTable.get? i).getD 0 = N.next.getD i 0 := by
    rw [nextTable, List.IndexTree.get?_ofList, List.getD_eq_getElem?_getD]
  have hg (i : ℕ) : (N.gateTable.get? i).getD (.not, []) = N.gates.getD i (.not, []) := by
    rw [gateTable, List.IndexTree.get?_ofList, List.getD_eq_getElem?_getD]
  simp only [nodeFast, hn, hg]
  unfold node nodeWith
  by_cases h1 : j < N.inputs
  · simp only [h1, ↓reduceIte, List.getD_ofFn_eq_dite]
    exact congrArg _ (funext fun _ => testBit_packBits (us t) ⟨j, h1⟩)
  by_cases h2 : j < N.inputs + N.regs
  · simp only [h1, h2, ↓reduceIte, List.getD_ofFn_eq_dite, show j - N.inputs < N.regs by omega,
      dite_true]
    split_ifs
    · exact congrArg _ (funext fun _ => testBit_packBits x ⟨j - N.inputs, by omega⟩)
    · rfl
  · simp only [h1, h2, ↓reduceIte]

/-- **The clauses of a node by lookup** are its clauses. -/
theorem nodeClausesFast_eq (t j : ℕ) :
    N.nodeClausesFast P us x t j = N.nodeClauses P us x t j := by
  rw [nodeClausesFast, nodeClauses, nodeFast_eq, faultTable,
    Buckets.filter_get_build _ _ _ _ fun p _ hp => ?_]
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  rw [faultKey, faultKey, hp.1, hp.2]

/-- The silence clauses from the packed run are the silence clauses. -/
theorem silenceClausesFast_eq : N.silenceClausesFast P us x = N.silenceClauses P us x := by
  simp only [silenceClausesFast, silenceClauses, testBit_valueBits]

/-- The counter clauses of at most the allowed faults are counter clauses. -/
theorem mem_counterClauses_of_mem_upTo {m : ℕ} (hm : m ≤ P.allowed.length) {c : Clause ℕ}
    (hc : c ∈ N.counterClausesUpTo P k m) : c ∈ N.counterClauses P k := by
  simp only [counterClauses, counterClausesUpTo, List.mem_append, List.mem_flatMap,
    List.mem_range] at hc ⊢
  rcases hc with hc | ⟨i, hi, hc⟩
  · exact .inl hc
  · exact .inr ⟨i, by omega, hc⟩

/-- **The formula of a valid part is part of the whole formula.** -/
theorem mem_faultCNF_of_mem_faultCNFOn {D : FaultCNFPart} (hD : D.valid N P = true)
    {c : Clause ℕ} (hc : c ∈ N.faultCNFOn P us x k D) : c ∈ N.faultCNF P us x k := by
  simp only [FaultCNFPart.valid, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hD
  simp only [faultCNFOn, List.mem_cons, List.mem_append, List.mem_flatMap,
    silenceClausesFast_eq] at hc
  simp only [faultCNF, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_range]
  rcases hc with rfl | ((⟨p, hp, hc⟩ | hc) | hc)
  · exact .inl rfl
  · rw [nodeClausesFast_eq] at hc
    exact .inr (.inl (.inl ⟨p.1, (hD.2 p hp).1, p.2, (hD.2 p hp).2, hc⟩))
  · exact .inr (.inl (.inr hc))
  · exact .inr (.inr (mem_counterClauses_of_mem_upTo hD.1 hc))

/-- **Detection by a certificate on chosen nodes**: if the nodes are valid and `checkLRATKernel`
accepts the certificate on their formula, then `k` faults are detected. -/
theorem faultDetected_of_checkLRATKernel_on {D : FaultCNFPart}
    {cert : Array Std.Tactic.BVDecide.LRAT.IntAction}
    (h : (D.valid N P && (N.faultCNFOn P us x k D).checkLRATKernel cert) = true) :
    FaultDetected P us x k := by
  rw [Bool.and_eq_true] at h
  refine faultDetected_of_not_satisfiable fun ⟨σ, hσ⟩ => ?_
  refine CNF.not_satisfiable_of_checkLRATRat ((CNF.checkLRATKernel_eq_checkLRATRat _ _) ▸ h.2)
    ⟨σ, ?_⟩
  rw [CNF.eval, List.all_eq_true] at hσ ⊢
  exact fun c hc => hσ c (mem_faultCNF_of_mem_faultCNFOn h.1 hc)

/-- **Listed clauses of a valid part are entailed by the fault formula**: the facts a certificate
checked in segments (`Cslib.Logic.PL.CNF.checkSegment`) starts from. A caller checks the clauses of
a few nodes per declaration, listed in the order of the part's formula. -/
theorem entails_faultCNF_of_part {D : FaultCNFPart} {A : List (ℕ × Clause ℕ)}
    (h : (D.valid N P && (A.map Prod.snd).isSublist (N.faultCNFOn P us x k D)) = true) :
    CNF.Entails (N.faultCNF P us x k) A := by
  rw [Bool.and_eq_true] at h
  exact CNF.Entails.of_isSublist (fun _ => mem_faultCNF_of_mem_faultCNFOn h.1) h.2

/-- **Detection by a certificate checked in segments**: if the fault formula entails a list of
numbered clauses containing the empty clause, then `k` faults are detected. -/
theorem faultDetected_of_entails {A : List (ℕ × Clause ℕ)}
    (h : CNF.Entails (N.faultCNF P us x k) A) (he : (A.any fun e => e.2.isEmpty) = true) :
    FaultDetected P us x k :=
  faultDetected_of_not_satisfiable (h.not_satisfiable he)

/-! ### Client: a triplicated register with a dead gate -/

/-- The majority of the operands `I0`, `I1`, `I2` of a lookup table. -/
private abbrev maj : Op := .lut4 0xE8E8

/-- A triplicated register as in `Cslib.Digital.Netlist.faultCNF`'s client (flip-flops `0`, `1`,
`2`, voters `3`, `4`, `5`, the alert `8` raised when the copies disagree), with a gate `9` that
nothing reads. -/
private def tmrDead : Netlist where
  inputs := 0
  next := [3, 4, 5]
  gates := [(maj, [0, 1, 2, 0]), (maj, [0, 1, 2, 0]), (maj, [0, 1, 2, 0]), (.xor, [0, 1]),
    (.xor, [1, 2]), (.or, [6, 7]), (.and, [3, 4])]

/-- The copies are observed over two cycles, with every fault at the flip-flops, the voters and
the dead gate. -/
private def tmrDeadSpec : FaultSpec := ⟨[0, 1, 2], 8, 2, Fault.grid [0, 1, 2, 3, 4, 5, 9] 2⟩

/-- The part of the formula a generator keeps: the signals that the copies and the alert read
within the two cycles (not the dead gate, nor the voters in the last cycle), and the counter of the
first `33` of the `42` allowed faults, the last faults at these signals. -/
private def tmrDeadPart : FaultCNFPart :=
  ⟨(List.range 9).map (0, ·) ++ [(1, 0), (1, 1), (1, 2), (1, 6), (1, 7), (1, 8)], 33⟩

/-- An LRAT certificate for the part from the state `0`, found by CaDiCaL and trimmed by
`drat-trim`. -/
private def tmrDeadCertZero : Array Std.Tactic.BVDecide.LRAT.IntAction :=
  #[.addRup 427 #[46, 22, 23, 24, 47, 48, -49] #[14], .addRup 459 #[46, 28, 29, 30, 47, 48,
    -50] #[78], .addRup 491 #[46, 34, 35, 36, 47, 48, -51] #[142], .addRup 523 #[-2, 47, 48]
    #[255, 256, 210, 207, 215], .addRup 525 #[54, -53] #[217, 216], .addRup 526 #[-54] #[258,
    256, 254], .addRup 529 #[-63, 64] #[253, 252], .addRup 530 #[48, 19, 20, 21, 34, 35, 36]
    #[526, 525, 215, 211, 207, 523, 491, 254, 259, 529, 251, 234, 247, 243, 257], .addRup 531
    #[72, -46] #[273, 274, 4, 268, 2, 264], .addRup 532 #[85, -47] #[526, 525, 215, 305, 8,
    208, 300, 531, 278, 283, 288, 293, 298, 296, 306, 6], .addRup 533 #[-48] #[526, 525, 212,
    12, 532, 310, 315, 320, 325, 330, 322, 332, 10], .addRup 547 #[-84, 50, -57, 91] #[308,
    228, 313, 320, 321, 226, 315, 311], .addRup 548 #[-19, 49, 50, 51] #[526, 525, 533, 211,
    523, 254, 259, 529, 251, 235, 248, 244, 220, 337, 335, 330, 325, 547, 303, 298, 293, 288,
    289, 283, 218, 279], .addRup 549 #[57, 58] #[526, 525, 533, 211, 523, 254, 259, 529, 251,
    243, 257], .addRup 550 #[58] #[526, 525, 533, 211, 523, 254, 259, 529, 247, 549], .addRup
    553 #[49, 34, 35, 36, 50] #[526, 525, 215, 533, 211, 207, 523, 254, 259, 529, 251, 550,
    248, 244, 220, 491, 548, 236, 530, 347, 345, 340, 335, 330, 325, 547, 303, 298, 293, 288,
    289, 283, 218, 279], .addRup 554 #[90, 50] #[526, 525, 533, 211, 523, 254, 259, 529, 550,
    248, 318, 313, 319, 228, 309, 226], .addRup 555 #[103, 34, 35, 36, -96] #[533, 350, 338,
    345, 343, 351, 346, 530, 341], .addRup 556 #[50, 34, 35, 36] #[526, 525, 215, 533, 211,
    207, 554, 323, 328, 333, 555, 355, 360, 553, 352, 357, 427, 362], .addRup 557 #[102, 34,
    35, 36] #[533, 348, 343, 349, 344, 339, 530], .addRup 558 #[109, 34, 35, 36] #[526, 525,
    215, 533, 211, 207, 523, 254, 259, 529, 251, 550, 248, 244, 365, 360, 355, 557, 353, 356,
    358, 361, 366, 427, 220, 555, 333, 328, 323, 318, 313, 308, 303, 298, 293, 288, 289, 283,
    218, 279], .addRup 559 #[34, 35, 36] #[526, 525, 215, 533, 211, 207, 558, 370, 375, 380,
    385, 390, 556, 382, 387, 459, 392], .addRup 560 #[108] #[526, 525, 215, 533, 211, 207,
    523, 254, 259, 529, 251, 550, 248, 244, 363, 358, 353, 348, 343, 338, 333, 328, 323, 364,
    359, 354, 427, 220, 318, 313, 308, 303, 298, 293, 288, 289, 283, 218, 279], .addRup 572
    #[121] #[526, 525, 215, 533, 211, 207, 523, 254, 259, 529, 251, 550, 248, 244, 560, 368,
    373, 378, 383, 388, 395, 396, 390, 391, 385, 386, 380, 459, 375, 554, 370, 323, 365, 328,
    360, 333, 355, 338, 350, 343, 345, 348, 340, 353, 356, 335, 358, 361, 330, 366, 325, 427,
    547, 220, 303, 298, 293, 288, 289, 283, 218, 279], .addEmpty 585 #[572, 400, 405, 410,
    412, 415, 417, 420, 559, 422]]

/-- The certificate from the state `1`. -/
private def tmrDeadCertOne : Array Std.Tactic.BVDecide.LRAT.IntAction :=
  #[.addRup 455 #[-46, 22, 23, 24, -47, -48, 49] #[74], .addRup 487 #[-46, 28, 29, 30, -47,
    -48, 50] #[138], .addRup 490 #[-46, -30, -47, -48, 50] #[141], .addRup 519 #[-46, 34, 35,
    36, -47, -48, 51] #[202], .addRup 523 #[-2, -47, -48] #[256, 255, 213, 208, 215], .addRup
    525 #[54, -53] #[217, 216], .addRup 526 #[-54] #[258, 256, 254], .addRup 529 #[-63, 64]
    #[253, 252], .addRup 530 #[-48, 19, 20, 21, 34, 35, 36] #[526, 525, 215, 212, 523, 208,
    254, 519, 259, 529, 251, 238, 248, 244, 257], .addRup 531 #[70, 46] #[268, 269, 5, 264,
    2], .addRup 532 #[83, 47] #[526, 525, 215, 300, 9, 207, 531, 273, 278, 283, 288, 293, 296,
    301, 6], .addRup 533 #[48] #[526, 525, 13, 211, 532, 305, 310, 315, 320, 325, 322, 327,
    10], .addRup 547 #[-84, -50, 57, 89] #[308, 233, 315, 316, 230, 311], .addRup 548 #[-19,
    -49, -50, -51] #[526, 525, 533, 212, 523, 254, 259, 529, 251, 337, 335, 330, 325, 320,
    239, 247, 243, 547, 225, 303, 298, 293, 288, 283, 284, 279, 222], .addRup 549 #[-20, -49,
    -50, -51] #[526, 525, 533, 212, 523, 254, 259, 529, 251, 342, 340, 335, 330, 325, 320,
    240, 247, 243, 547, 225, 303, 298, 293, 288, 283, 284, 279, 222], .addRup 550 #[-57, -58]
    #[526, 525, 533, 212, 523, 254, 259, 529, 251, 244, 257], .addRup 551 #[-58] #[526, 525,
    533, 212, 523, 254, 259, 529, 550, 248], .addRup 554 #[88, -50] #[526, 525, 533, 212, 523,
    254, 259, 529, 551, 247, 313, 314, 233, 309, 230], .addRup 555 #[101, 34, 35, 36, -96]
    #[526, 525, 215, 533, 212, 208, 551, 345, 338, 519, 241, 346, 530, 341], .addRup 556
    #[-49, 34, 35, 36, -50] #[526, 525, 215, 533, 212, 208, 551, 519, 241, 549, 530, 548],
    .addRup 557 #[-50, 34, 35, 36] #[526, 525, 215, 533, 212, 208, 554, 318, 323, 328, 333,
    555, 350, 355, 360, 556, 352, 357, 455, 362], .addRup 558 #[100, 34, 35, 36] #[526, 525,
    215, 533, 212, 208, 551, 343, 344, 519, 339, 530, 241], .addRup 559 #[107, 34, 35, 36]
    #[526, 525, 215, 533, 212, 523, 208, 254, 259, 529, 251, 551, 247, 243, 360, 557, 355,
    490, 350, 558, 348, 353, 356, 358, 361, 555, 333, 328, 323, 318, 313, 308, 303, 298, 293,
    288, 283, 284, 279, 289, 222, 455, 366, 370, 375, 380, 382, 385, 487, 387], .addRup 560
    #[34, 35, 36] #[526, 525, 215, 533, 212, 208, 557, 559, 365, 370, 375, 380, 385, 490, 382,
    487, 387], .addRup 561 #[108] #[526, 525, 215, 533, 212, 523, 208, 254, 259, 529, 251,
    551, 247, 243, 363, 358, 353, 348, 343, 338, 333, 328, 323, 318, 364, 359, 354, 455, 225,
    313, 308, 303, 298, 293, 288, 283, 284, 279, 222], .addRup 573 #[121] #[526, 525, 215,
    533, 212, 523, 208, 254, 259, 529, 251, 551, 247, 243, 561, 368, 373, 378, 383, 388, 395,
    396, 390, 391, 385, 386, 380, 487, 375, 554, 370, 318, 365, 323, 360, 328, 355, 333, 350,
    338, 345, 343, 340, 348, 335, 353, 356, 330, 358, 361, 325, 366, 320, 455, 547, 225, 303,
    298, 293, 288, 283, 284, 279, 222], .addEmpty 586 #[573, 400, 405, 410, 412, 415, 417,
    420, 560, 422]]

/-- **Any two faults at the flip-flops, the voters and the dead gate are detected or harmless**,
from both consistent states, by certificates on a part of the formula. -/
private example (b : Bool) :
    FaultDetected (N := tmrDead) tmrDeadSpec (fun _ _ => false) (fun _ => b) 2 := by
  cases b
  · exact faultDetected_of_checkLRATKernel_on (D := tmrDeadPart) (cert := tmrDeadCertZero)
      (by decide +kernel)
  · exact faultDetected_of_checkLRATKernel_on (D := tmrDeadPart) (cert := tmrDeadCertOne)
      (by decide +kernel)

/-! ### Client: the same certificate in segments -/

/-- Numbered clauses from DIMACS integers. -/
private def dimacsDB (l : List (ℕ × List Int)) : List (ℕ × Clause ℕ) :=
  l.map fun e => (e.1, Clause.ofDIMACS e.2)

/-- The clauses of the nodes of `tmrDeadPart` that the certificate reads, numbered as in the
part's formula. -/
private def tmrDeadNodeClauses : List (ℕ × Clause ℕ) := dimacsDB [
    (2, [4, 5, 6, -46]), (4, [-5, -46]), (6, [10, 11, 12, -47]), (8, [-11, -47]),
    (10, [16, 17, 18, -48]), (12, [-17, -48]), (14, [46, 47, 48, 46, 22, 23, 24, -49]),
    (78, [46, 47, 48, 46, 28, 29, 30, -50]), (142, [46, 47, 48, 46, 34, 35, 36, -51]),
    (207, [-46, 47, 52]), (208, [46, -47, 52]), (210, [47, 48, -53]), (211, [-47, 48, 53]),
    (212, [47, -48, 53]), (215, [-52, 53, 54]), (216, [52, -53, 54]), (217, [-52, -53, 54]),
    (218, [49, 7, 8, 9, -56]), (220, [49, -8, -56]), (226, [50, 13, 14, 15, -57]),
    (228, [50, -14, -57]), (234, [51, 19, 20, 21, -58]), (235, [51, -19, 58]),
    (236, [51, -20, -58]), (243, [-56, 57, 62]), (244, [56, -57, 62]), (247, [-57, 58, 63]),
    (248, [57, -58, 63]), (251, [-62, 63, 64]), (252, [62, -63, 64]), (253, [-62, -63, 64])]

/-- The silence and counter clauses that the certificate reads. -/
private def tmrDeadTailClauses : List (ℕ × Clause ℕ) := dimacsDB [
    (254, [2, 3]), (255, [-2, 46, 47, 48]), (256, [-2, -54]), (257, [-3, 56, 57, 58]),
    (258, [-3, -54]), (259, [-3, -64]), (264, [-4, 68]), (268, [-68, 70]), (273, [-70, 72]),
    (274, [-6, 72]), (278, [-72, 74]), (279, [-7, 74]), (283, [-74, 76]), (288, [-76, 78]),
    (289, [-9, 78]), (293, [-78, 80]), (296, [-10, -78, 81]), (298, [-80, 82]), (300, [-81, 83]),
    (303, [-82, 84]), (305, [-83, 85]), (306, [-12, -82, 85]), (308, [-84, 86]), (309, [-13, 86]),
    (310, [-85, 87]), (311, [-13, -84, 87]), (313, [-86, 88]), (315, [-87, 89]), (318, [-88, 90]),
    (319, [-15, 90]), (320, [-89, 91]), (321, [-15, -88, 91]), (322, [-16, -91]), (323, [-90, 92]),
    (325, [-91, 93]), (328, [-92, 94]), (330, [-93, 95]), (332, [-18, -95]), (333, [-94, 96]),
    (335, [-95, 97]), (337, [-19, -97]), (338, [-96, 98]), (339, [-19, 98]), (340, [-97, 99]),
    (341, [-19, -96, 99]), (343, [-98, 100]), (344, [-20, 100]), (345, [-99, 101]),
    (346, [-20, -98, 101]), (347, [-21, -101]), (348, [-100, 102]), (349, [-21, 102]),
    (350, [-101, 103]), (351, [-21, -100, 103]), (352, [-22, -103]), (353, [-102, 104]),
    (354, [-22, 104]), (355, [-103, 105]), (356, [-22, -102, 105]), (357, [-23, -105]),
    (358, [-104, 106]), (359, [-23, 106]), (360, [-105, 107]), (361, [-23, -104, 107]),
    (362, [-24, -107]), (363, [-106, 108]), (364, [-24, 108]), (365, [-107, 109]),
    (366, [-24, -106, 109]), (368, [-108, 110]), (370, [-109, 111]), (373, [-110, 112]),
    (375, [-111, 113]), (378, [-112, 114]), (380, [-113, 115]), (382, [-28, -115]),
    (383, [-114, 116]), (385, [-115, 117]), (386, [-28, -114, 117]), (387, [-29, -117]),
    (388, [-116, 118]), (390, [-117, 119]), (391, [-29, -116, 119]), (392, [-30, -119]),
    (395, [-119, 121]), (396, [-30, -118, 121]), (400, [-121, 123]), (405, [-123, 125]),
    (410, [-125, 127]), (412, [-34, -127]), (415, [-127, 129]), (417, [-35, -129]),
    (420, [-129, 131]), (422, [-36, -131])]

/-- The first segment of `tmrDeadCertZero`, as CaDiCaL wrote it with its deletions: the numbers of
the clauses it reads, its steps, and the clauses it adds that the second segment reads. -/
private def tmrDeadSeg0Ids : List ℕ := [
    2, 4, 6, 8, 10, 12, 14, 78, 142, 207, 208, 210, 211, 212, 215, 216, 217, 218, 220, 226, 228,
    234, 235, 236, 243, 244, 247, 248, 251, 252, 253, 254, 255, 256, 257, 258, 259, 264, 268, 273,
    274, 278, 279, 283, 288, 289, 293, 296, 298, 300, 303, 305, 306, 308, 309, 310, 311, 313, 315,
    318, 319, 320, 321, 322, 325, 330, 332, 335, 337, 338, 340, 341, 343, 345, 346, 347, 350, 351]
private def tmrDeadSeg0Steps : List Std.Tactic.BVDecide.LRAT.IntAction := [
    .addRup 427 #[46, 22, 23, 24, 47, 48, -49] #[14], .del #[14],
    .addRup 459 #[46, 28, 29, 30, 47, 48, -50] #[78], .del #[78],
    .addRup 491 #[46, 34, 35, 36, 47, 48, -51] #[142], .del #[142],
    .addRup 523 #[-2, 47, 48] #[255, 256, 210, 207, 215], .del #[255, 210],
    .addRup 525 #[54, -53] #[217, 216], .del #[217, 216], .addRup 526 #[-54] #[258, 256, 254],
    .del #[258, 256], .addRup 529 #[-63, 64] #[253, 252], .del #[253, 252],
    .addRup 530 #[48, 19, 20, 21, 34, 35, 36] #[526, 525, 215, 211, 207, 523, 491, 254, 259, 529,
      251, 234, 247, 243, 257],
    .del #[234], .addRup 531 #[72, -46] #[273, 274, 4, 268, 2, 264],
    .del #[273, 274, 4, 268, 2, 264],
    .addRup 532 #[85, -47] #[526, 525, 215, 305, 8, 208, 300, 531, 278, 283, 288, 293, 298, 296,
      306, 6],
    .del #[305, 8, 208, 300, 531, 278, 296, 306, 6],
    .addRup 533 #[-48] #[526, 525, 212, 12, 532, 310, 315, 320, 325, 330, 322, 332, 10],
    .del #[212, 12, 532, 310, 322, 332, 10],
    .addRup 547 #[-84, 50, -57, 91] #[308, 228, 313, 320, 321, 226, 315, 311],
    .del #[320, 321, 315, 311],
    .addRup 548 #[-19, 49, 50, 51] #[526, 525, 533, 211, 523, 254, 259, 529, 251, 235, 248, 244,
      220, 337, 335, 330, 325, 547, 303, 298, 293, 288, 289, 283, 218, 279],
    .del #[235, 337],
    .addRup 549 #[57, 58] #[526, 525, 533, 211, 523, 254, 259, 529, 251, 243, 257],
    .del #[243, 257], .addRup 550 #[58] #[526, 525, 533, 211, 523, 254, 259, 529, 247, 549],
    .del #[247, 549],
    .addRup 553 #[49, 34, 35, 36, 50] #[526, 525, 215, 533, 211, 207, 523, 254, 259, 529, 251, 550,
      248, 244, 220, 491, 548, 236, 530, 347, 345, 340, 335, 330, 325, 547, 303, 298, 293, 288,
      289, 283, 218, 279],
    .del #[491, 548, 236, 347],
    .addRup 554 #[90, 50] #[526, 525, 533, 211, 523, 254, 259, 529, 550, 248, 318, 313, 319, 228,
      309, 226],
    .del #[319, 228, 309, 226],
    .addRup 555 #[103, 34, 35, 36, -96] #[533, 350, 338, 345, 343, 351, 346, 530, 341]]
private def tmrDeadSeg0 : List (ℕ × Clause ℕ) := dimacsDB [
    (427, [46, 22, 23, 24, 47, 48, -49]), (459, [46, 28, 29, 30, 47, 48, -50]),
    (523, [-2, 47, 48]), (525, [54, -53]), (526, [-54]), (529, [-63, 64]),
    (530, [48, 19, 20, 21, 34, 35, 36]), (533, [-48]), (547, [-84, 50, -57, 91]), (550, [58]),
    (553, [49, 34, 35, 36, 50]), (554, [90, 50]), (555, [103, 34, 35, 36, -96])]

/-- The second segment: the numbers of the clauses it reads, its steps, and the empty clause. -/
private def tmrDeadSeg1Ids : List ℕ := [
    207, 211, 215, 218, 220, 244, 248, 251, 254, 259, 279, 283, 288, 289, 293, 298, 303, 308, 313,
    318, 323, 325, 328, 330, 333, 335, 338, 339, 340, 343, 344, 345, 348, 349, 350, 352, 353, 354,
    355, 356, 357, 358, 359, 360, 361, 362, 363, 364, 365, 366, 368, 370, 373, 375, 378, 380, 382,
    383, 385, 386, 387, 388, 390, 391, 392, 395, 396, 400, 405, 410, 412, 415, 417, 420, 422, 427,
    459, 523, 525, 526, 529, 530, 533, 547, 550, 553, 554, 555]
private def tmrDeadSeg1Steps : List Std.Tactic.BVDecide.LRAT.IntAction := [
    .addRup 556 #[50, 34, 35, 36] #[526, 525, 215, 533, 211, 207, 554, 323, 328, 333, 555, 355,
      360, 553, 352, 357, 427, 362],
    .del #[553, 352, 357, 362],
    .addRup 557 #[102, 34, 35, 36] #[533, 348, 343, 349, 344, 339, 530],
    .del #[349, 344, 339, 530],
    .addRup 558 #[109, 34, 35, 36] #[526, 525, 215, 533, 211, 207, 523, 254, 259, 529, 251, 550,
      248, 244, 365, 360, 355, 557, 353, 356, 358, 361, 366, 427, 220, 555, 333, 328, 323, 318,
      313, 308, 303, 298, 293, 288, 289, 283, 218, 279],
    .del #[557, 555],
    .addRup 559 #[34, 35, 36] #[526, 525, 215, 533, 211, 207, 558, 370, 375, 380, 385, 390, 556,
      382, 387, 459, 392],
    .del #[558, 556, 382, 387, 392],
    .addRup 560 #[108] #[526, 525, 215, 533, 211, 207, 523, 254, 259, 529, 251, 550, 248, 244, 363,
      358, 353, 348, 343, 338, 333, 328, 323, 364, 359, 354, 427, 220, 318, 313, 308, 303, 298,
      293, 288, 289, 283, 218, 279],
    .del #[363, 364, 359, 354, 318, 313, 308],
    .addRup 572 #[121] #[526, 525, 215, 533, 211, 207, 523, 254, 259, 529, 251, 550, 248, 244, 560,
      368, 373, 378, 383, 388, 395, 396, 390, 391, 385, 386, 380, 459, 375, 554, 370, 323, 365,
      328, 360, 333, 355, 338, 350, 343, 345, 348, 340, 353, 356, 335, 358, 361, 330, 366, 325,
      427, 547, 220, 303, 298, 293, 288, 289, 283, 218, 279],
    .del #[525, 215, 211, 207, 523, 254, 259, 529, 251, 248, 244, 368, 373, 378, 383, 388, 395,
      396, 390, 391, 385, 386, 380, 459, 375, 554, 370, 323, 365, 328, 360, 333, 355, 338, 350,
      343, 345, 348, 340, 353, 356, 335, 358, 361, 330, 366, 325, 427, 547, 220, 303, 298, 293,
      288, 289, 283, 218, 279],
    .addEmpty 585 #[572, 400, 405, 410, 412, 415, 417, 420, 559, 422]]
private def tmrDeadSeg1 : List (ℕ × Clause ℕ) := dimacsDB [
    (585, [])]

/-- The formula of the client. -/
private abbrev tmrDeadCNF : CNF ℕ :=
  tmrDead.faultCNF tmrDeadSpec (fun _ _ => false) (fun _ => false) 2

/-- **The certificate from the state `0` checked in two segments**, each reading only the clauses
its hints name: facts about the clauses of the part's nodes and about its silence and counter
clauses, then the two segments. -/
private example : FaultDetected (N := tmrDead) tmrDeadSpec (fun _ _ => false) (fun _ => false) 2 :=
  have hn : CNF.Entails tmrDeadCNF tmrDeadNodeClauses :=
    entails_faultCNF_of_part (D := ⟨tmrDeadPart.nodes, 0⟩) (by decide +kernel)
  have ht : CNF.Entails tmrDeadCNF tmrDeadTailClauses :=
    entails_faultCNF_of_part (D := ⟨[], 33⟩) (by decide +kernel)
  have h₀ : CNF.Entails tmrDeadCNF tmrDeadSeg0 :=
    CNF.Entails.of_checkSegment (steps := tmrDeadSeg0Steps) (by decide +kernel)
      ((hn.append ht).selectIds tmrDeadSeg0Ids)
  have h₁ : CNF.Entails tmrDeadCNF tmrDeadSeg1 :=
    CNF.Entails.of_checkSegment (steps := tmrDeadSeg1Steps) (by decide +kernel)
      ((hn.append (ht.append h₀)).selectIds tmrDeadSeg1Ids)
  faultDetected_of_entails h₁ (by decide +kernel)

end Netlist

end Cslib.Digital
