/-
Copyright (c) 2026 Luka Uljaj, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luka Uljaj, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Plesnik.Routed
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.SplitIfs

/-!
# Numbering the vertices of the routed graph

Adapted from Luka Uljaj's rolling-die-np, commit
e66bec0db4b21567cfb6b5411a1b718ccc0cec54, DiceReduction/PlesnikNumbering.lean.
-/

public section

namespace Cslib.Complexity.Plesnik

variable {V W : Type} {m n r k : ℕ}
open SlotGraph

/-- Executable dense vertex names with inverse functions verified at both ends. -/
structure Numbering (V : Type) where
  /-- The number of vertex labels. -/
  size : Nat
  /-- Assign an ordinal label to a vertex. -/
  encode : V → Fin size
  /-- Recover a vertex from its ordinal label. -/
  decode : Fin size → V
  left : ∀ v, decode (encode v) = v
  right : ∀ i, encode (decode i) = i

namespace Numbering

private theorem decode_of_encode_val (num : Numbering V) {u : V} {k : ℕ}
    (hk : k < num.size) (h : (num.encode u).val = k) : num.decode ⟨k, hk⟩ = u :=
  (congrArg num.decode (Fin.ext h.symm)).trans (num.left u)

/-- Use the existing ordinal labels of `Fin n`. -/
@[expose] def fin (n : Nat) : Numbering (Fin n) := ⟨n, id, id, fun _ => rfl, fun _ => rfl⟩

/-- Number the left summand first, then the right summand. -/
@[expose] def sum (a : Numbering V) (b : Numbering W) : Numbering (Sum V W) where
  size := a.size + b.size
  encode := Sum.elim (fun v => (a.encode v).castAdd b.size)
    (fun w => Fin.natAdd a.size (b.encode w))
  decode := Fin.addCases (fun i => Sum.inl (a.decode i)) (fun j => Sum.inr (b.decode j))
  left := by rintro (v|w) <;> simp [a.left, b.left]
  right := Fin.addCases (fun i => by simp [a.right]) (fun j => by simp [b.right])

/-- Number the two ends of each of the four relay pairs consecutively. -/
@[expose] def fourPairs : Numbering (Fin 4 × Bool) where
  size := 8
  encode z := ⟨2 * z.1.val + (if z.2 then 1 else 0), by split <;> omega⟩
  decode i := (⟨i.val/2, by omega⟩, i.val % 2 == 1)
  left := by
    rintro ⟨i, b⟩
    exact (by decide : ∀ (k : Fin 4) (s : Bool),
      ((⟨(2 * k.val + (if s then 1 else 0))/2, by split <;> omega⟩ : Fin 4),
        (2 * k.val + (if s then 1 else 0)) % 2 == 1) = (k, s)) i b
  right := by decide

/-- Number the repeated stations in order, followed by the final station. -/
@[expose] def line (a : Numbering V) (b : Numbering W) : (k : Nat) → Numbering (Station.Line V W k)
  | 0 => b
  | k + 1 => a.sum (line a b k)

theorem line_size (a : Numbering V) (b : Numbering W) (k : Nat) :
    (line a b k).size = k * a.size + b.size := by
  induction k with
  | zero => simp [line]
  | succ k ih =>
    change a.size + (line a b k).size = (_ + 1) * _ + _
    rw [ih, Nat.succ_mul]
    omega

/-- Number vertices of the base graph in station order. -/
@[expose] def baseNumbering (m r n : Nat) : Numbering (Base.Vertex m r n) :=
  let pair := (fin 2).sum (fin 2)
  line (fin 24) (line (fin 2) (line pair pair n) r) m

theorem base_size (m r n : Nat) : (baseNumbering m r n).size = 24 * m + 2 * r + 4 * n + 4 := by
  simp only [baseNumbering, line_size, sum, fin]
  omega

private theorem encode_line_cell (a : Numbering V) (b : Numbering W) (count : ℕ)
    (i : Fin count) (v : V) :
    ((line a b count).encode (Station.atCell count i v)).val =
      i.val * a.size + (a.encode v).val := by
  induction count with
  | zero => exact Fin.elim0 i
  | succ count ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · change (a.encode v).val = 0 * a.size + (a.encode v).val
      simp
    · change a.size + ((line a b count).encode (Station.atCell count j v)).val = _
      rw [ih]
      simp [Nat.add_mul, Nat.add_assoc, Nat.add_comm]

private theorem encode_line_tail (a : Numbering V) (b : Numbering W) (count : ℕ) (v : W) :
    ((line a b count).encode (Station.atTail count v)).val =
      count * a.size + (b.encode v).val := by
  induction count with
  | zero => simp [line, Station.atTail]
  | succ count ih =>
    change a.size + ((line a b count).encode (Station.atTail count v)).val = _
    rw [ih, Nat.succ_mul]
    omega

/-- The numeric slot source of a clause position, relay, or signed variable. -/
@[expose] def branchNumber : Base.Branch m r n → ℕ
  | .literal c i => 24 * c.val + (ThreeOr.site i).val
  | .relay j => 24 * m + 2 * j.val
  | .variable x positive => 24 * m + 2 * r + 4 * x.val + if positive then 0 else 2
  | .spare positive => 24 * m + 2 * r + 4 * n + if positive then 0 else 2

/-- Every patch source in the initial numbering is even. -/
theorem branchNumber_mod_two (v : Base.Branch m r n) : branchNumber v % 2 = 0 := by
  cases v with
  | literal _ i =>
    have := (by decide : ∀ j : Fin 3, (ThreeOr.site j).val % 2 = 0) i
    simp only [branchNumber]
    omega
  | relay _ =>
    simp only [branchNumber]
    omega
  | «variable» _ b | spare b =>
    cases b <;> simp only [branchNumber, Bool.false_eq_true, ite_false, ite_true] <;> omega

/-- Clause vertices occupy consecutive blocks in station order. -/
theorem encode_baseClauseVertex (c : Fin m) (u : Fin 24) :
    ((baseNumbering m r n).encode
      (Station.atCell (W := Base.Middle r n) m c u)).val = 24 * c.val + u.val := by
  simp [baseNumbering, encode_line_cell, fin, Nat.mul_comm]

/-- The arithmetic slot labels agree with the typed base numbering. -/
theorem encode_baseVertex (v : Base.Branch m r n) :
    ((baseNumbering m r n).encode (Base.vertex v)).val = branchNumber v := by
  cases v with
  | literal c i => exact encode_baseClauseVertex c (ThreeOr.site i)
  | relay _ =>
    simp [baseNumbering, Base.vertex, branchNumber, encode_line_tail, encode_line_cell,
      fin, Nat.mul_comm]
  | «variable» _ positive | spare positive =>
    cases positive <;>
      simp [baseNumbering, Base.vertex, branchNumber, encode_line_tail, encode_line_cell,
        Base.pairSite, sum, fin, Nat.mul_comm, Nat.add_assoc]

/-- A literal's basic slot originally leads to the next label in its clause cap. -/
theorem encode_baseLiteral_bypass (c : Fin m) (i : Fin 3) :
    let v : Base.Branch m r n := .literal c i
    let g := Base.base m r n
    ((baseNumbering m r n).encode (g.dest (Base.vertex v) false)).val =
      branchNumber v + 1 := by
  have valid : ThreeOr.site i ≠ ThreeOr.clauseStation.exit :=
    (by decide : ∀ j, ThreeOr.site j ≠ ThreeOr.clauseStation.exit) i
  have bypass :
      (ThreeOr.clauseStation.dest (ThreeOr.site i) false).val = (ThreeOr.site i).val + 1 :=
    (by decide : ∀ j, (ThreeOr.clauseStation.dest (ThreeOr.site j) false).val =
      (ThreeOr.site j).val + 1) i
  dsimp only [Base.base, Base.vertex]
  rw [Station.close_dest_atCell ThreeOr.clauseStation _ m c _ _ valid, encode_baseClauseVertex,
    bypass]
  exact (Nat.add_assoc ..).symm

/-- Variable and spare branches use the station order, two labels per sign. -/
theorem branchNumber_signedVariable (i : Fin (n + 1)) (positive : Bool) :
    branchNumber (Base.signedVariable (m := m) (r := r) i positive) =
      24 * m + 2 * r + 2 * (2 * i.val + (!positive).toNat) := by
  refine Fin.lastCases ?_ (fun x => ?_) i <;> cases positive <;>
    simp [Base.signedVariable, branchNumber] <;> omega

private theorem encode_baseMiddle_dest (u v : Base.Middle r n) (slot : Bool)
    (internal : (Station.line doubleStation (Station.line Base.varPair Base.varPair n) r).dest
      u slot = v)
    (notExit : u ≠ (Station.line doubleStation (Station.line Base.varPair Base.varPair n) r).exit) :
    let tailNum := ((fin 2).sum (fin 2)).line ((fin 2).sum (fin 2)) n
    let midNum := (fin 2).line tailNum r
    ((baseNumbering m r n).encode ((Base.base m r n).dest (Station.atTail m u) slot)).val =
      m * 24 + (midNum.encode v).val := by
  let mid := Station.line doubleStation (Station.line Base.varPair Base.varPair n) r
  let host := Station.line ThreeOr.clauseStation mid m
  obtain ⟨target, nonexit⟩ := Station.internal_atTail ThreeOr.clauseStation mid m u slot notExit
  change mid.dest u slot = v at internal
  change ((baseNumbering m r n).encode (host.close.dest (Station.atTail m u) slot)).val = _
  rw [show host.close.dest (Station.atTail m u) slot = Station.atTail m v by
    simp only [Station.close, host, nonexit, ite_false, target, internal]]
  exact encode_line_tail _ _ m v

/-- Both original slots of a relay lead to the relay's exit label. -/
theorem encode_baseRelay_dest (i : Fin r) (slot : Bool) :
    let v : Base.Branch m r n := .relay i
    let g := Base.base m r n
    ((baseNumbering m r n).encode (g.dest (Base.vertex v) slot)).val = branchNumber v + 1 := by
  obtain ⟨step, internal⟩ := Station.internal_atCell doubleStation
    (Station.line Base.varPair Base.varPair n) r i 0 slot (by decide)
  exact (encode_baseMiddle_dest (m := m) _ _ slot step internal).trans <|
    (congrArg (m * 24 + ·) (encode_line_cell _ _ _ _ _)).trans
      (show m * 24 + (i.val * 2 + 1) = 24 * m + 2 * i.val + 1 by omega)

private theorem encode_baseTail_dest (u v : Base.Tail n) (slot : Bool)
    (internal : (Station.line Base.varPair Base.varPair n).dest u slot = v)
    (notExit : u ≠ (Station.line Base.varPair Base.varPair n).exit) :
    let tailNum := ((fin 2).sum (fin 2)).line ((fin 2).sum (fin 2)) n
    ((baseNumbering m r n).encode ((Base.base m r n).dest
      (Station.atTail m (Station.atTail r u)) slot)).val =
      m * 24 + r * 2 + (tailNum.encode v).val := by
  obtain ⟨target, nonexit⟩ := Station.internal_atTail doubleStation
    (Station.line Base.varPair Base.varPair n) r u slot notExit
  exact (encode_baseMiddle_dest (m := m) _ _ slot (internal ▸ target) nonexit).trans <|
    (congrArg (m * 24 + ·) (encode_line_tail _ _ _ _)).trans (Nat.add_assoc _ _ _).symm

private theorem encode_varPair_dest (positive slot : Bool) :
    (((fin 2).sum (fin 2)).encode (Base.varPair.dest (Base.pairSite positive) slot)).val =
      (if positive then 0 else 2) + 1 := by
  cases positive <;> rfl

/-- Both slots at a variable station's source originally lead to the next label,
the exit of that signed station. -/
theorem encode_baseVariable_dest (x : Fin n) (positive slot : Bool) :
    let v : Base.Branch m r n := .variable x positive
    let g := Base.base m r n
    ((baseNumbering m r n).encode (g.dest (Base.vertex v) slot)).val =
      branchNumber v + 1 := by
  obtain ⟨target, nonexit⟩ := Station.internal_atCell Base.varPair Base.varPair n x
    (Base.pairSite positive) slot (by cases positive <;> decide)
  refine (encode_baseTail_dest (m := m) (r := r) _ _ slot target nonexit).trans ?_
  rw [encode_line_cell, encode_varPair_dest]
  change m * 24 + r * 2 + (x.val * 4 + ((if positive then 0 else 2) + 1)) =
    (24 * m + 2 * r + 4 * x.val + (if positive then 0 else 2)) + 1
  omega

/-- The signed branch and its exit use the two consecutive labels of that station,
including in the spare pair. -/
theorem encode_baseSignedVariable_dest (i : Fin (n + 1)) (positive slot : Bool) :
    let v : Base.Branch m r n := Base.signedVariable i positive
    ((baseNumbering m r n).encode
      ((Base.base m r n).dest (Base.vertex v) slot)).val = branchNumber v + 1 := by
  refine Fin.lastCases ?_ (fun x => by
    simpa only [Base.signedVariable, Fin.lastCases_castSucc] using
      encode_baseVariable_dest (m := m) (r := r) x positive slot) i
  simp only [Base.signedVariable, Fin.lastCases_last]
  obtain ⟨target, nonexit⟩ := Station.internal_atTail Base.varPair Base.varPair n
    (Base.pairSite positive) slot (by cases positive <;> decide)
  refine (encode_baseTail_dest (m := m) (r := r) _ _ slot target nonexit).trans ?_
  rw [encode_line_tail, encode_varPair_dest]
  change m * 24 + r * 2 + (n * 4 + ((if positive then 0 else 2) + 1)) =
    (24 * m + 2 * r + 4 * n + (if positive then 0 else 2)) + 1
  omega

private abbrev variablePairNumbering := (fin 2).sum (fin 2)

private theorem variableTail_bridge (i : Fin (n + 1)) (positive : Bool)
    (next : i.val < n ∨ positive = true) :
    let tail := Station.line Base.varPair Base.varPair n
    let num := variablePairNumbering.line variablePairNumbering n
    let x := 2 * (2 * i.val + (!positive).toNat)
    ∃ u v, (num.encode u).val = x + 1 ∧ (num.encode v).val = x + 2 ∧
      tail.dest u false = v ∧ (∀ b, tail.enabled u b = !b) ∧ u ≠ tail.exit := by
  cases positive with
  | false =>
    have hi : i.val < n := next.resolve_right (by decide)
    let j : Fin n := ⟨i.val, hi⟩
    refine ⟨Station.atCell n j (Sum.inr 1),
      if h : j.val + 1 < n then Station.atCell n ⟨j.val + 1, h⟩ (Sum.inl 0)
        else Station.atTail n (Sum.inl 0),
      (encode_line_cell _ _ _ _ _).trans (show i.val * 4 + 3 = 2 * (2 * i.val + 1) + 1 by omega),
      ?_, Station.dest_atCell_exit Base.varPair Base.varPair n j false,
      fun b => by rw [Station.enabled_atCell]; cases b <;> rfl,
      Station.atCell_ne_line_exit Base.varPair Base.varPair n j _⟩
    split
    · exact (encode_line_cell _ _ _ _ _).trans
        (show (i.val + 1) * 4 + 0 = 2 * (2 * i.val + 1) + 2 by omega)
    · exact (encode_line_tail _ _ _ _).trans
        (show n * 4 + 0 = 2 * (2 * i.val + 1) + 2 by
          change ¬(i.val + 1 < n) at *
          omega)
  | true =>
    have within : (Sum.inl (1 : Fin 2) : Base.Pair) ≠ Base.varPair.exit := Sum.inl_ne_inr
    refine Fin.lastCases ?_ (fun j => ?_) i
    · obtain ⟨hd, hn⟩ := Station.internal_atTail Base.varPair Base.varPair n _ false within
      exact ⟨Station.atTail n (Sum.inl 1), Station.atTail n (Sum.inr 0),
        (encode_line_tail _ _ n _).trans (show n * 4 + 1 = 2 * (2 * n + 0) + 1 by omega),
        (encode_line_tail _ _ n _).trans (show n * 4 + 2 = 2 * (2 * n + 0) + 2 by omega),
        hd, fun b => by rw [Station.enabled_atTail]; cases b <;> rfl, hn⟩
    · obtain ⟨hd, hn⟩ := Station.internal_atCell Base.varPair Base.varPair n j _ false within
      exact ⟨Station.atCell n j (Sum.inl 1), Station.atCell n j (Sum.inr 0),
        (encode_line_cell _ _ n j _).trans (show j.val * 4 + 1 = 2 * (2 * j.val + 0) + 1 by omega),
        (encode_line_cell _ _ n j _).trans (show j.val * 4 + 2 = 2 * (2 * j.val + 0) + 2 by omega),
        hd, fun b => by rw [Station.enabled_atCell]; cases b <;> rfl, hn⟩

/-- A signed variable station other than the final spare station sends its
enabled basic exit slot to the next station's entry label. Its alternate exit slot is disabled. -/
theorem baseVariableBridge_basic (i : Fin (n + 1)) (positive : Bool)
    (next : i.val < n ∨ positive = true) :
    let num := baseNumbering m r n
    let label := 24 * m + 2 * r + 2 * (2 * i.val + (!positive).toNat) + 1
    let src : Fin num.size := ⟨label, by
      have h := i.isLt
      have bit : (!positive).toNat ≤ 1 := by cases positive <;> decide
      rw [base_size]
      omega⟩
    let g := Base.base m r n
    g.enabled (num.decode src) false = true ∧
      (num.encode (g.dest (num.decode src) false)).val = label + 1 ∧
      g.enabled (num.decode src) true = false := by
  obtain ⟨u, v, hu, hv, dest, flags, nonexit⟩ := variableTail_bridge i positive next
  let old : Base.Vertex m r n := Station.atTail m (Station.atTail r u)
  have enc : ((baseNumbering m r n).encode old).val =
      24 * m + 2 * r + 2 * (2 * i.val + (!positive).toNat) + 1 := by
    simp only [old, baseNumbering, encode_line_tail]
    change m * 24 + (r * 2 + _) = _
    rw [hu]
    omega
  have destLabel := encode_baseTail_dest (m := m) (r := r) u v false dest nonexit
  dsimp only at destLabel
  rw [hv] at destLabel
  dsimp only
  rw [decode_of_encode_val (baseNumbering m r n) _ enc]
  have enabled (b : Bool) : (Base.base m r n).enabled old b = !b := by
    simpa only [Base.base, Station.close, old, Station.enabled_atTail] using flags b
  exact ⟨enabled false, destLabel.trans (by omega), enabled true⟩

/-- A relay's basic exit slot leads to the next numbered station.
The last relay leads to the variable rail. The alternate exit slot is disabled. -/
theorem baseRelayBridge_basic (i : Fin r) :
    let num := baseNumbering m r n
    let label := 24 * m + 2 * i.val + 1
    let src : Fin num.size := ⟨label, by
      change 24 * m + 2 * i.val + 1 < (baseNumbering m r n).size
      have hi := i.isLt
      rw [base_size]
      omega⟩
    let g := Base.base m r n
    g.enabled (num.decode src) false = true ∧
      (num.encode (g.dest (num.decode src) false)).val = label + 1 ∧
      g.enabled (num.decode src) true = false := by
  let tail := Station.line Base.varPair Base.varPair n
  let u : Base.Middle r n := Station.atCell r i doubleStation.exit
  let v : Base.Middle r n := if h : i.val + 1 < r then
      Station.atCell r ⟨i.val + 1, h⟩ doubleStation.entry else Station.atTail r tail.entry
  let old : Base.Vertex m r n := Station.atTail m u
  have destLabel := encode_baseMiddle_dest (m := m) u v false
    (Station.dest_atCell_exit doubleStation tail r i false)
    (Station.atCell_ne_line_exit doubleStation tail r i doubleStation.exit)
  have enc : ((baseNumbering m r n).encode old).val = 24 * m + 2 * i.val + 1 :=
    (encode_line_tail _ _ _ _).trans <|
      (congrArg (m * 24 + ·) (encode_line_cell _ _ _ _ _)).trans
        (show m * 24 + (i.val * 2 + 1) = _ by omega)
  dsimp only
  rw [decode_of_encode_val (baseNumbering m r n) _ enc]
  have flags (s : Bool) : (Base.base m r n).enabled old s = !s := by
    simp only [old, u, Base.base, Station.close, Station.enabled_atTail, Station.enabled_atCell]
    cases s <;> rfl
  refine ⟨flags false, destLabel.trans ?_, flags true⟩
  unfold v
  split
  · exact (congrArg (m * 24 + ·) (encode_line_cell _ _ _ _ _)).trans
      (show m * 24 + ((i.val + 1) * 2 + 0) = _ by omega)
  · rw [encode_line_tail, show ((variablePairNumbering.line variablePairNumbering n).encode
      tail.entry).val = 0 by cases n <;> rfl]
    change m * 24 + (r * 2 + 0) = _
    omega

/-- The basic exit slot of a clause leads to the first label of the next station. -/
theorem encode_baseClauseExit_dest (i : Fin m) :
    let u := Station.atCell (W := Base.Middle r n) m i ThreeOr.clauseStation.exit
    ((baseNumbering m r n).encode ((Base.base m r n).dest u false)).val = 24 * (i.val + 1) := by
  let midNum := (fin 2).line (variablePairNumbering.line variablePairNumbering n) r
  let mid := Station.line doubleStation (Station.line Base.varPair Base.varPair n) r
  let host := Station.line ThreeOr.clauseStation mid m
  have close : host.close.dest (Station.atCell m i ThreeOr.clauseStation.exit) false =
      host.dest (Station.atCell m i ThreeOr.clauseStation.exit) false :=
    ite_eq_right (Station.atCell_ne_line_exit ThreeOr.clauseStation mid m i _)
  change (((fin 24).line midNum m).encode (host.close.dest _ false)).val = _
  rw [close, show host.dest _ false = _ from
    Station.dest_atCell_exit ThreeOr.clauseStation mid m i false]
  split
  · exact (encode_line_cell _ _ _ _ _).trans (show (i.val + 1) * 24 + 0 = _ by omega)
  · rw [encode_line_tail, show (midNum.encode mid.entry).val = 0 by cases r <;> cases n <;> rfl]
    change m * 24 + 0 = _
    omega

/-- The basic exit slot of a clause is enabled and leads to the next clause's entry or, for the
last clause, to the entry of the remainder of the host. The alternate exit slot is disabled. -/
theorem baseClauseBridge_basic (i : Fin m) :
    let num := baseNumbering m r n
    let src : Fin num.size := ⟨24 * i.val + 17, by
      have hi := i.isLt
      rw [base_size]
      omega⟩
    let g := Base.base m r n
    g.enabled (num.decode src) false = true ∧
      (num.encode (g.dest (num.decode src) false)).val = 24 * (i.val + 1) ∧
      g.enabled (num.decode src) true = false := by
  dsimp only
  have hcl : ((baseNumbering m r n).encode
      (Station.atCell (W := Base.Middle r n) m i ThreeOr.clauseStation.exit)).val =
      24 * i.val + 17 := encode_baseClauseVertex i ThreeOr.clauseStation.exit
  rw [decode_of_encode_val (baseNumbering m r n) _ hcl]
  refine ⟨?_, encode_baseClauseExit_dest i, ?_⟩ <;>
    dsimp only [Base.base, Station.close] <;> rw [Station.enabled_atCell] <;> rfl

private theorem encode_base_root (m r n : ℕ) :
    ((baseNumbering m r n).encode (Base.base m r n).root).val = 0 := by
  cases m <;> cases r <;> cases n <;> rfl

/-- The final spare station's basic exit slot closes the host cycle at label zero.
Its alternate exit slot is disabled. -/
theorem baseReturn_basic (m r n : ℕ) :
    let num := baseNumbering m r n
    let src : Fin num.size := ⟨num.size - 1, by
      change (baseNumbering m r n).size - 1 < (baseNumbering m r n).size
      rw [base_size]
      omega⟩
    let g := Base.base m r n
    g.enabled (num.decode src) false = true ∧
      (num.encode (g.dest (num.decode src) false)).val = 0 ∧
      g.enabled (num.decode src) true = false := by
  let tail := Station.line Base.varPair Base.varPair n
  let mid := Station.line doubleStation tail r
  let host := Station.line ThreeOr.clauseStation mid m
  have exitEq : host.exit =
      Station.atTail m (Station.atTail r (Station.atTail n Base.varPair.exit)) := by
    simp only [host, mid, tail, Station.line_exit]
  have label : ((baseNumbering m r n).encode host.exit).val = (baseNumbering m r n).size - 1 := by
    rw [exitEq]
    simp only [baseNumbering, encode_line_tail]
    change m * 24 + (r * 2 + (n * 4 + 3)) = (baseNumbering m r n).size - 1
    rw [base_size]
    omega
  dsimp only
  rw [decode_of_encode_val (baseNumbering m r n) _ label]
  have enabled (b : Bool) : host.enabled host.exit b = !b := by
    rw [exitEq]
    simp only [host, mid, tail, Station.enabled_atTail]
    cases b <;> rfl
  exact ⟨enabled false,
    (by simp only [Base.base, host, mid, tail, Station.close, eq_self, ite_true] :
      (Base.base m r n).dest host.exit false = (Base.base m r n).root) ▸ encode_base_root m r n,
    enabled true⟩

/-- Extend a numbering by eight consecutive labels for each expansion. -/
@[expose] def expandedNumbering {V : Type} (a : Numbering V) : (n : Nat) → Numbering (expanded n V)
  | 0 => a
  | n + 1 => expandedNumbering (a.sum (fin 8)) n

theorem expanded_size {V : Type} (a : Numbering V) (n : Nat) :
    (expandedNumbering a n).size = a.size + 8 * n := by
  match n with
  | 0 => simp [expandedNumbering]
  | k + 1 =>
    have ih := expanded_size (a.sum (fin 8)) k
    change (expandedNumbering (a.sum (fin 8)) k).size = _
    rw [ih]
    change a.size + 8 + 8 * k = _
    omega

/-- Extend the existing numbering to the new vertices of one gadget patch. -/
@[expose] def installNumbering [DecidableEq V] (g : SlotGraph V) (a : Numbering V) :
    (op : Patch V) → Numbering (install g op).Vertex
  | .single _ => a.sum (fin 8)
  | .crossing _ _ => expandedNumbering ((a.sum (fin 8)).sum fourPairs) 5

private theorem expandedNumbering_old_val {V : Type} (a : Numbering V) (k : ℕ) (v : V) :
    ((expandedNumbering a k).encode (oldVertex k v)).val = (a.encode v).val := by
  match k with
  | 0 => rfl
  | k + 1 => exact expandedNumbering_old_val (a.sum (fin 8)) k (.inl v)

/-- A vertex keeps its numerical label when a patch is installed. -/
theorem installNumbering_old_val [DecidableEq V] (g : SlotGraph V) (a : Numbering V)
    (op : Patch V) (v : V) :
    ((installNumbering g a op).encode ((install g op).original v)).val = (a.encode v).val := by
  cases op
  · rfl
  · exact expandedNumbering_old_val ((a.sum (fin 8)).sum fourPairs) 5 (.inl (.inl v))

/-- The number of fresh vertices introduced by a patch. -/
@[expose] def added : Patch V → Nat
  | .single _ => 8
  | .crossing _ _ => 56

theorem install_size [DecidableEq V] (g : SlotGraph V) (a : Numbering V) (op : Patch V) :
    (installNumbering g a op).size = a.size + added op := by
  cases op with
  | single _ => rfl
  | crossing _ _ =>
    rw [installNumbering, expanded_size]
    rfl

/-- Extend a numbering through a patch program in installation order. -/
@[expose] def program {W : Type} [DecidableEq W] (g : SlotGraph W) (loc : V → W) (a : Numbering W) :
    (ops : List (Patch V)) → Numbering (patchProgram g loc ops).Vertex
  | [] => a
  | op :: ops =>
    let step := install g (op.map loc)
    letI := step.decEq
    program step.graph (step.original ∘ loc) (installNumbering g a (op.map loc)) ops

theorem program_size {W : Type} [DecidableEq W] (g : SlotGraph W) (loc : V → W)
    (a : Numbering W) (ops : List (Patch V)) :
    (program g loc a ops).size = a.size + (ops.map added).sum := by
  match ops with
  | [] => simp [program]
  | op :: ops =>
    let step := install g (op.map loc)
    let _ := step.decEq
    have ih := program_size step.graph (step.original ∘ loc) (installNumbering g a (op.map loc)) ops
    change (program step.graph _ _ ops).size = _
    rw [ih, install_size]
    cases op <;> simp [Patch.map, added, Nat.add_assoc]

/-- Installing a program appends vertex labels. Every original vertex keeps its number,
so a program's slots can be named by their initial numbers. -/
theorem program_old_val {W : Type} [DecidableEq W] (g : SlotGraph W)
    (loc : V → W) (a : Numbering W) (ops : List (Patch V)) (v : W) :
    ((program g loc a ops).encode ((patchProgram g loc ops).original v)).val =
      (a.encode v).val := by
  match ops with
  | [] => rfl
  | op :: ops =>
    let step := install g (op.map loc)
    let _ := step.decEq
    exact (program_old_val step.graph (step.original ∘ loc)
      (installNumbering g a (op.map loc)) ops (step.original v)).trans
      (installNumbering_old_val g a (op.map loc) v)

/-- Consecutive numbering keeps the label of every vertex already present after the prefix. -/
theorem program_prefix_val {V W : Type} [DecidableEq W] (g : SlotGraph W)
    (loc : V → W) (a : Numbering W) (before after : List (Patch V))
    (v : (patchProgram g loc before).Vertex) :
    ((program g loc a (before ++ after)).encode (patchProgramInclusion g loc before after v)).val =
      ((program g loc a before).encode v).val := by
  match before with
  | [] => exact program_old_val g loc a after v
  | op :: rest =>
    let step := install g (op.map loc)
    let _ := step.decEq
    exact program_prefix_val step.graph (step.original ∘ loc)
      (installNumbering g a (op.map loc)) rest after v

/-- A slot added in the prefix keeps its destination. Every suffix operation names only
original vertices, whose labels are below the initial numbering size. -/
theorem program_prefix_fresh_dest {V W : Type} [DecidableEq W] (g : SlotGraph W)
    (loc : V → W) (a : Numbering W) (before after : List (Patch V))
    (t : Tag (patchProgram g loc before).Vertex)
    (fresh : a.size ≤ ((program g loc a before).encode t.1).val) :
    let incl := patchProgramInclusion g loc before after
    (patchProgram g loc (before ++ after)).graph.dest (incl t.1) t.2 =
      incl ((patchProgram g loc before).graph.dest t.1 t.2) := by
  refine patchProgramInclusion_dest_of_not_replaced _ _ _ _ _ fun op _ hit => ?_
  obtain ⟨u, _, eq⟩ := List.mem_map.mp (Patch.ports_map _ _ ▸ hit)
  have ht : (patchProgram g loc before).original (loc u.1) = t.1 := congrArg Prod.fst eq
  have old := program_old_val g loc a before (loc u.1)
  rw [ht] at old
  omega

/-- Replace the vertices of a slot graph with their assigned ordinal labels. -/
@[expose] def renumber (num : Numbering V) (g : SlotGraph V) : SlotGraph (Fin num.size) where
  root := num.encode g.root
  dest i b := num.encode (g.dest (num.decode i) b)
  enabled i b := g.enabled (num.decode i) b

/-- In the numbered result of a patch program, an untouched original slot still
points to its destination's original label. -/
theorem program_old_dest_of_not_replaced {W : Type} [DecidableEq W] (g : SlotGraph W)
    (loc : V → W) (a : Numbering W) (ops : List (Patch V)) (t : Tag W)
    (unchanged : ∀ op ∈ ops, t ∉ (op.map loc).ports) :
    let out := patchProgram g loc ops
    let num := program g loc a ops
    (num.encode (out.graph.dest (out.original t.1) t.2)).val =
      (a.encode (g.dest t.1 t.2)).val := by
  dsimp only
  rw [patchProgram_dest_of_not_replaced g loc ops t unchanged]
  exact program_old_val g loc a ops (g.dest t.1 t.2)

/-- Renumbering before an XOR installation agrees with appending the eight names
to the original numbering after installation. -/
theorem renumber_xor [DecidableEq V] (num : Numbering V) (g : SlotGraph V) (a b : Tag V) :
    (num.sum (fin 8)).renumber (g.xor a b) =
      ((fin num.size).sum (fin 8)).renumber
        ((num.renumber g).xor (num.encode a.1, a.2) (num.encode b.1, b.2)) := by
  let tag (t : Tag V) : Tag (Fin num.size) := (num.encode t.1, t.2)
  have tag_eq (u : Fin num.size) (s : Bool) (t : Tag V) :
      (u, s) = tag t ↔ (num.decode u, s) = t := by
    rcases t with ⟨v, _⟩
    have h : u = num.encode v ↔ num.decode u = v :=
      ⟨fun eq => (congrArg num.decode eq).trans (num.left v),
        fun eq => (num.right u).symm.trans (congrArg num.encode eq)⟩
    simp [tag, h]
  let g' := num.renumber g
  let left : SlotGraph (Fin (num.size + 8)) := (num.sum (fin 8)).renumber (g.xor a b)
  let right : SlotGraph (Fin (num.size + 8)) :=
    ((fin num.size).sum (fin 8)).renumber (g'.xor (tag a) (tag b))
  have port_dest (q : Bool) :
      g'.dest (port (tag a) (tag b) q).1 (port (tag a) (tag b) q).2 =
        num.encode (g.dest (port a b q).1 (port a b q).2) := by
    cases q <;> simp [g', port, tag, renumber, num.left]
  change left = right
  refine SlotGraph.ext rfl (funext fun u => funext fun s => Fin.ext ?_)
    (funext fun u => funext fun s => ?_)
  · refine Fin.addCases (motive := fun i => (left.dest i s).val = (right.dest i s).val)
      (fun i => ?_) (fun i => ?_) u
    · simp only [left, right, renumber, sum, fin, Fin.addCases_left, id_eq, SlotGraph.xor,
        SlotGraph.encode, tag_eq, g']
      split_ifs <;> rfl
    · simp only [left, right, renumber, sum, fin, Fin.addCases_right, id_eq,
        SlotGraph.xor, port_dest]
      fin_cases i <;> cases s <;> rfl
  · refine Fin.addCases (motive := fun i => left.enabled i s = right.enabled i s)
      (fun i => ?_) (fun i => ?_) u
    · simp only [left, right, renumber, sum, fin, Fin.addCases_left, id_eq, SlotGraph.xor, g']
    · simp only [left, right, renumber, sum, fin, Fin.addCases_right, id_eq, SlotGraph.xor]

private theorem mapTour {V W} {D : V → V → Prop} {E : W → W → Prop} (f : V → W) (g : W → V)
    (left : ∀ u, g (f u) = u) (right : ∀ v, f (g v) = v) (lift : ∀ u v, D u v → E (f u) (f v))
    {root : V} (h : Tour.HamiltonianCycle D root) : Tour.HamiltonianCycle E (f root) := by
  obtain ⟨xs, r, nd, all⟩ := h
  have steps {u : V} {ys : List V} (w : Tour.TourSteps D root u ys) :
      Tour.TourSteps E (f root) (f u) (ys.map f) := by
    induction w with
    | close e => exact .close (lift _ _ e)
    | hop e _ ih => exact .hop (lift _ _ e) ih
  exact ⟨xs.map f, steps r, nd.map (fun {_ _} eq => by simpa [left] using congrArg g eq),
    fun v => List.mem_map.mpr ⟨g v, all _, right v⟩⟩

theorem renumber_cycle (num : Numbering V) (g : SlotGraph V) :
    Tour.HamiltonianCycle (renumber num g).adj (renumber num g).root ↔
      Tour.HamiltonianCycle g.adj g.root := by
  constructor
  · intro cert
    have e (u v) (ok : (renumber num g).adj u v) : g.adj (num.decode u) (num.decode v) := by
      obtain ⟨b, allowed, dest⟩ := ok
      exact ⟨b, allowed, by simpa [renumber, num.left] using congrArg num.decode dest⟩
    simpa [renumber, num.left] using mapTour num.decode num.encode num.right num.left e cert
  · exact mapTour num.encode num.decode num.left num.right fun u v ⟨b, h, r⟩ =>
      ⟨b, by simpa [renumber, num.left], by simp [renumber, num.left, r]⟩

end Numbering
namespace Layout

/-- The ordinal numbering obtained by extending the base numbering through the routed patches. -/
@[expose] def numbering (F : Formula n) : Numbering (routedGraph F).Vertex :=
  Numbering.program (Base.base F.length (relayNames F).length n) Base.vertex
    (Numbering.baseNumbering F.length (relayNames F).length n) (routedProgram F)

/-- Every original branch retains its arithmetic source label through the entire patch program. -/
theorem numbered_branch (F : Formula n) (v : Name F) :
    ((numbering F).encode ((routedGraph F).original (Base.vertex v))).val =
      Numbering.branchNumber v :=
  (Numbering.program_old_val _ _ _ _ _).trans (Numbering.encode_baseVertex v)

/-- The routed slot graph expressed with its assigned ordinal labels. -/
@[expose] def numberedGraph (F : Formula n) := (numbering F).renumber (routedGraph F).graph

theorem numbered_hamiltonian (F : Formula n) :
    Tour.HamiltonianCycle (numberedGraph F).adj (numberedGraph F).root ↔ ∃ v, satisfies v F :=
  ((numbering F).renumber_cycle _).trans (routed_hamiltonian F)

theorem exact_size (F : Formula n) :
    (numbering F).size = 24 * F.length + 2 * (relayNames F).length + 4 * n + 4 +
      ((routedProgram F).map Numbering.added).sum :=
  (Numbering.program_size _ _ _ _).trans (by rw [Numbering.base_size])

end Layout
end Cslib.Complexity.Plesnik
