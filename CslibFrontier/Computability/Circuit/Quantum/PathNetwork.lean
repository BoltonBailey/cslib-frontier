/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Quantum.PathSum
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ExplicitTables
public import CslibFrontier.Foundations.Data.List.LastOccurrence
import CslibFrontier.Foundations.Data.BitString.WordCount
import CslibFrontier.Foundations.Data.List.Boole
import CslibFrontier.Foundations.Data.List.GetD
import CslibFrontier.Foundations.Data.List.SumIndicator
import CslibFrontier.Foundations.Data.ZMod.NatCast
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Flatten

/-!
# The acceptance gap of a circuit as a tensor contraction

The acceptance gap of a list of gate codes (`Cslib.Quantum.acceptGap`) is the contraction of an
explicit Boolean tensor network (`Cslib.Quantum.PathNetwork.network`) built from the circuit and a
mirror copy of it (`Cslib.Quantum.PathNetwork.contraction_network`). More generally, for a list `S`
of *measured* qubits, the network computes the projected gap `Cslib.Quantum.onesGap S` of the event
that every qubit of `S` reads `1`; acceptance is the case `S = [0]`. This is the form in which the
contraction algorithm of [OpenAI2026ETH], Theorem D.1, simulates quantum circuits exactly.

**Occurrences.** The *qubits* of a gate code are its target and then its controls
(`Cslib.Quantum.GateCode.qubits`). Listing them gate by gate numbers the *occurrences*
`0, …, N - 1` of qubits in gates (`Cslib.Quantum.PathNetwork.occurrences`); gate `i` owns the
occurrences from `base gs i` on. The last occurrence of qubit `j` before position `p`
(`Cslib.ForMathlib.List.lastOcc`) is where the value of `j` entering position `p` was written.

**The network.** It has two *copies*, `c = 0` and `c = 1`, of the circuit. In copy `c`, occurrence
`u` has the *segment* `c N + u`, with an *out* edge `2 (c N + u)` and a *link* edge
`2 (c N + u) + 1`, so there are `4 N` edges.

* **Gate vertices (rows).** In each copy, gate `i` has a vertex with the out edges of its
  occurrences and, for each of its qubits written by an earlier gate, the link edge of that earlier
  occurrence. A qubit not written before is read from the input register instead
  (`Cslib.Quantum.PathNetwork.inPort`). The tensor (`Cslib.Quantum.PathNetwork.gateEntry`) is, for
  the Hadamard gate, `neg` when the input and output bits of the target are both one and `1`
  otherwise; for a classical gate it is the indicator that the outputs are the gate applied to the
  inputs.
* **Glue vertices (rows).** The link edges of the last occurrence of each qubit in the two copies
  meet at a glue vertex with the equality tensor, or, for a measured qubit, the tensor that requires
  both bits to be one. A *scalar* vertex without ports requires the input bit of every measured
  qubit that no gate touches to be one.
* **Segment vertices (columns).** Each segment joins its out and link edges with the equality
  tensor.

So every edge joins a row to a column, every vertex has at most six ports, and untouched qubits
cost nothing. The gate tables are bounded tables for the degree bound six
(`Cslib.Circuits.Frontier.ExplicitTensorNetwork.boundedTable`). With `neg = -1`, an assignment of
nonzero weight is a pair of paths of the path sum
(`Cslib.Quantum.pathRun`) ending in the same register with every measured qubit equal to one, and
its weight is the product of their signs, so the contraction is `onesGap S`
(`Cslib.Quantum.PathNetwork.contraction_network`). The network is defined for any value `neg` of
the Hadamard sign, so that over `ℕ` it can carry `2 ^ P - 1`, which is `-1` modulo `2 ^ P`
(`Cslib.Quantum.PathNetwork.contraction_network_mod`).

## Main definitions

* `Cslib.Quantum.PathNetwork.occurrences`, `Cslib.Quantum.PathNetwork.base`: occurrences of qubits.
* `Cslib.Quantum.PathNetwork.gateEntry`: the tensor of a gate.
* `Cslib.Quantum.PathNetwork.inPort`, `Cslib.Quantum.PathNetwork.gatePorts`,
  `Cslib.Quantum.PathNetwork.inBit`, `Cslib.Quantum.PathNetwork.gateVertex`,
  `Cslib.Quantum.PathNetwork.acceptTable`, `Cslib.Quantum.PathNetwork.glueVertex`,
  `Cslib.Quantum.PathNetwork.scalarVertex`: the vertices.
* `Cslib.Quantum.PathNetwork.network`: the network of a circuit, with its number of rows.

## Main results

* `Cslib.Quantum.PathNetwork.contraction_network`: with the Hadamard sign `-1`, the contraction
  is the projected gap.
* `Cslib.Quantum.PathNetwork.network_mapTables`,
  `Cslib.Quantum.PathNetwork.contraction_network_mod`: over `ℕ`, with the Hadamard sign
  `2 ^ P - 1`, the contraction modulo `2 ^ P` is the projected gap once `P` exceeds the number
  of Hadamard gates.
* `Cslib.Quantum.PathNetwork.numEdges_network`,
  `Cslib.Quantum.PathNetwork.length_vertices_network`,
  `Cslib.Quantum.PathNetwork.maxDegree_network_le`,
  `Cslib.Quantum.PathNetwork.length_table_network`,
  `Cslib.Quantum.PathNetwork.length_occurrences_le`: `4 N` edges for `N ≤ 3 L` occurrences of the
  `L` gates, degree at most six and full tables.
* `Cslib.Quantum.PathNetwork.exists_base_le_lt`, `Cslib.Quantum.PathNetwork.sum_readers`,
  `Cslib.Quantum.PathNetwork.isRowsFirstBipartite_network`: every occurrence lies in one gate and
  every link edge is read by one gate or its glue vertex, so the network is rows-first bipartite
  when the qubits of every gate are distinct.

## References

* [OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH], Theorem D.1 (p. 53).
-/

public section

namespace Cslib.Quantum.PathNetwork

open Cslib.Circuits.Frontier ExplicitTensorNetwork
open GateCode (qubits)
open Cslib.ForMathlib.List (lastOcc lastOcc_succ lastOcc_eq_some lastOcc_eq_none lastOcc_eq_some_of)

/-! ### Occurrences -/

/-- The occurrences of qubits in a list of gate codes, gate by gate. -/
@[expose] def occurrences (gs : List GateCode) : List ℕ := gs.flatMap qubits

/-- The number of the first occurrence of gate `i`. -/
@[expose] def base (gs : List GateCode) (i : ℕ) : ℕ := (occurrences (gs.take i)).length

/-! ### Tensors and vertices -/

section Vertices

variable {R : Type*} [Zero R] [One R]

/-- The tensor of the gate code `g` at the bits `ins` entering and `outs` leaving its qubits. For
the Hadamard gate it is `neg` when the target enters and leaves as one, and `1` otherwise; for a
classical gate it is `1` when the outputs are the gate applied to the inputs, and `0` otherwise. -/
@[expose] def gateEntry (neg : R) (g : GateCode) (ins outs : List Bool) : R :=
  if g.isHadamard then (if ins.headD false && outs.headD false then neg else 1)
  else if outs = (ins.headD false ^^ ins.tail.all id) :: ins.tail then 1 else 0

/-- The port at which a gate with first occurrence `b` reads the qubit `j` in copy `c`: the link
edge of the last earlier occurrence of `j`, or none when the gate reads `j` from the input. -/
@[expose] def inPort (gs : List GateCode) (c b j : ℕ) : Option ℕ :=
  (lastOcc (occurrences gs) j b).map fun w => 2 * (c * (occurrences gs).length + w) + 1

/-- The ports of gate `i` in copy `c`: the out edges of its occurrences, then its input ports. -/
@[expose] def gatePorts (gs : List GateCode) (c i : ℕ) : List ℕ :=
  (List.range (qubits (gs.getD i default)).length).map
      (fun k => 2 * (c * (occurrences gs).length + base gs i + k)) ++
    (qubits (gs.getD i default)).filterMap (inPort gs c (base gs i))

/-- The bit entering qubit `j` of gate `i` in copy `c` at the table position `idx`: the input bit
of `j`, or the bit of its input port. -/
@[expose] def inBit (X : List Bool) (gs : List GateCode) (c i idx j : ℕ) : Bool :=
  match inPort gs c (base gs i) j with
  | none => X.getD j false
  | some e => idx.testBit ((gatePorts gs c i).idxOf e)

/-- The vertex of gate `i` in copy `c`, for the input register `X`. -/
@[expose] def gateVertex (neg : R) (X : List Bool) (gs : List GateCode) (c i : ℕ) :
    List ℕ × List R :=
  (gatePorts gs c i, boundedTable 6 (gatePorts gs c i).length fun idx =>
    gateEntry neg (gs.getD i default) ((qubits (gs.getD i default)).map (inBit X gs c i idx))
      ((List.range (qubits (gs.getD i default)).length).map idx.testBit))

/-- The table on two ports that requires both bits to be one. -/
@[expose] def acceptTable : List R := [0, 0, 0, 1]

/-- The glue vertex of occurrence `w`, for the list `S` of measured qubits: when `w` is the last
occurrence of its qubit, it joins the link edges of `w` in the two copies, requiring equal bits,
and both bits one for a qubit of `S`. -/
@[expose] def glueVertex (S : List ℕ) (gs : List GateCode) (w : ℕ) : List ℕ × List R :=
  if lastOcc (occurrences gs) ((occurrences gs).getD w 0) (occurrences gs).length = some w then
    ([2 * w + 1, 2 * ((occurrences gs).length + w) + 1],
      if (occurrences gs).getD w 0 ∈ S then acceptTable else eqTable)
  else ([], [1])

/-- The scalar vertex: it requires the input bit of every qubit of `S` that no gate touches to be
one. -/
@[expose] def scalarVertex (S : List ℕ) (X : List Bool) (gs : List GateCode) : List ℕ × List R :=
  ([], [if ∀ j ∈ S, j ∈ occurrences gs ∨ X.getD j false = true then 1 else 0])

/-- **The network of a circuit** with the measured qubits `S`, the input register `X` and the
Hadamard sign `neg`, with its number of rows: the gate vertices of the two copies, the glue
vertices and the scalar vertex, then the segment vertices. -/
@[expose] def network (neg : R) (S : List ℕ) (X : List Bool) (gs : List GateCode) :
    ℕ × ExplicitTensorNetwork R :=
  (2 * gs.length + (occurrences gs).length + 1, ⟨2 * (2 * (occurrences gs).length),
    (List.range gs.length).map (gateVertex neg X gs 0) ++
        (List.range gs.length).map (gateVertex neg X gs 1) ++
        (List.range (occurrences gs).length).map (glueVertex S gs) ++ [scalarVertex S X gs] ++
      (List.range (2 * (occurrences gs).length)).map fun w => ([2 * w, 2 * w + 1], eqTable)⟩)

end Vertices

/-! ### Runs along the occurrences -/

/-- The sign `±1` of a Boolean. -/
private def sgn {R : Type*} [CommRing R] (σ : Bool) : R := if σ then -1 else 1

private theorem sgn_xor {R : Type*} [CommRing R] (σ τ : Bool) :
    (sgn (σ ^^ τ) : R) = sgn σ * sgn τ := by
  cases σ <;> cases τ <;> simp [sgn]

/-- The register `r` with the qubits `js` set to the bits `bs`, in order. -/
private def setQubits (r : ℕ → Bool) (js : List ℕ) (bs : List Bool) : ℕ → Bool :=
  (js.zip bs).foldl (fun r p => Function.update r p.1 p.2) r

private theorem setQubits_cons (r : ℕ → Bool) (j : ℕ) (js : List ℕ) (b : Bool) (bs : List Bool) :
    setQubits r (j :: js) (b :: bs) = setQubits (Function.update r j b) js bs := rfl

/-- Setting control qubits to their current bits changes nothing after the target. -/
private theorem setQubits_controls (r : ℕ → Bool) (t : ℕ) (b : Bool) (cs : List ℕ)
    (ht : t ∉ cs) :
    setQubits r (t :: cs) (b :: cs.map r) = Function.update r t b := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.mem_cons, not_or] at ht
    rw [setQubits_cons, List.map_cons, setQubits_cons,
      ← Function.update_of_ne (Ne.symm ht.1) b r, Function.update_eq_self]
    exact ih ht.2

/-- The weight of a run of the gates `gs` from the register `r` that writes the bits `ys` to the
qubits of the gates in turn, times `Φ` of the final register. -/
private def trajWeight {R : Type*} [Zero R] [One R] [Mul R] (neg : R) :
    List GateCode → (ℕ → Bool) → List Bool → ((ℕ → Bool) → R) → R
  | [], r, _, Φ => Φ r
  | g :: gs, r, ys, Φ => gateEntry neg g ((qubits g).map r) (ys.take (qubits g).length) *
      trajWeight neg gs (setQubits r (qubits g) (ys.take (qubits g).length))
        (ys.drop (qubits g).length) Φ

/-- The weight of a run is linear in the final function. -/
private theorem trajWeight_sum {R : Type*} [CommSemiring R] (neg : R) {ι : Type*} (I : Finset ι)
    (gs : List GateCode) (r : ℕ → Bool) (ys : List Bool) (f : ι → (ℕ → Bool) → R) :
    trajWeight neg gs r ys (fun r' => ∑ i ∈ I, f i r') = ∑ i ∈ I, trajWeight neg gs r ys (f i) := by
  induction gs generalizing r ys with
  | nil => rfl
  | cons g gs ih => simp only [trajWeight, ih, Finset.mul_sum]

private theorem occurrences_cons (g : GateCode) (gs : List GateCode) :
    occurrences (g :: gs) = qubits g ++ occurrences gs := List.flatMap_cons

/-- A sum over the bit strings of length `k` of an indicator of one string `v` of length `k`. -/
private theorem sum_ofFn_ite_eq {R : Type*} [AddCommMonoid R] {k : ℕ} (v : List Bool)
    (hv : v.length = k) (F : List Bool → R) :
    ∑ ys : Fin k → Bool, (if List.ofFn ys = v then F (List.ofFn ys) else 0) = F v := by
  subst hv
  rw [Fintype.sum_eq_single (fun i => v[i]) fun ys hys =>
    ite_eq_right fun h => hys (List.ofFn_injective (h.trans List.ofFn_getElem.symm))]
  simp

private theorem getD_set_eq_update (s : List Bool) {t : ℕ} (ht : t < s.length) (b : Bool) :
    (fun j => (s.set t b).getD j false) = Function.update (fun j => s.getD j false) t b :=
  funext fun j => by by_cases hj : j = t <;> simp [hj, Ne.symm, List.getD_eq_getElem?_getD, ht]

/-- **The runs along the occurrences sum to the path sum** (with an initial sign `σ`): summing the
weight of the runs over all bit strings written to the occurrences gives the sum over the paths
of the path simulation of their signs times `Φ` of their final registers. -/
private theorem sgn_mul_sum_trajWeight {R : Type*} [CommRing R] (gs : List GateCode)
    (s : List Bool) (hgs : ∀ g ∈ gs, g.WellFormed s.length) (σ : Bool) (Φ : (ℕ → Bool) → R) :
    sgn σ * ∑ ys : Fin (occurrences gs).length → Bool,
        trajWeight (-1) gs (fun j => s.getD j false) (List.ofFn ys) Φ =
      ∑ π : Fin (hadamardCount gs) → Bool,
        sgn (gs.foldl pathStep (s, List.ofFn π, σ)).2.2 *
          Φ (fun j => (gs.foldl pathStep (s, List.ofFn π, σ)).1.getD j false) := by
  induction gs generalizing s σ with
  | nil =>
    change sgn σ * ∑ _ : Fin 0 → Bool, _ = ∑ _ : Fin 0 → Bool, _
    simp [trajWeight]
  | cons g gs ih =>
    obtain ⟨hwf, hgs'⟩ := List.forall_mem_cons.1 hgs
    rw [occurrences_cons, List.length_append, BitString.sum_ofFn_append _ _
      (fun ys => trajWeight (-1) (g :: gs) (fun j => s.getD j false) ys Φ)]
    simp only [trajWeight, List.take_left' List.length_ofFn, List.drop_left' List.length_ofFn]
    obtain ⟨_ | _, t, cs⟩ := g
    · obtain ⟨_, hnd, hlt⟩ := hwf
      set b := s.getD t false ^^ cs.all fun c => s.getD c false
      set v := b :: cs.map fun j => s.getD j false
      have hentry (ys : List Bool) : gateEntry (-1 : R) ⟨false, t, cs⟩
          ((qubits ⟨false, t, cs⟩).map fun j => s.getD j false) ys = if ys = v then 1 else 0 := by
        simp [gateEntry, qubits, List.all_map, v, b]
      simp only [hentry, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_comm]
      simp_rw [fun zs =>
        sum_ofFn_ite_eq (k := (qubits ⟨false, t, cs⟩).length) v (by simp [v, qubits])
          (fun ys => trajWeight (-1) gs (setQubits (fun j => s.getD j false)
            (qubits ⟨false, t, cs⟩) ys) (List.ofFn zs) Φ),
        v, qubits, setQubits_controls _ _ _ _ (List.nodup_cons.mp hnd).1,
        ← getD_set_eq_update s (hlt t List.mem_cons_self)]
      exact ih (s.set t b) (by simpa using hgs') σ
    · obtain ⟨ht, rfl⟩ := hwf
      rw [show (qubits ⟨true, t, []⟩).length = 1 from rfl,
        ← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp, Finset.mul_sum,
        hadamardCount_cons_true, ← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [show List.ofFn ((Equiv.funUnique (Fin 1) Bool).symm c) = [c] from rfl]
      simp only [Fin.consEquiv_apply, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ,
        List.foldl_cons, pathStep, List.headD_cons, List.tail_cons, gateEntry, qubits,
        List.map_cons, List.map_nil, ↓reduceIte, setQubits_cons]
      rw [← getD_set_eq_update s ht c, ← Finset.mul_sum, ← mul_assoc,
        show sgn σ * (if (s.getD t false && c) = true then (-1 : R) else 1) =
          sgn (σ ^^ (s.getD t false && c)) from (sgn_xor σ _).symm]
      exact ih (s.set t c) (by simpa using hgs') (σ ^^ (s.getD t false && c))

/-! ### Occurrences of gates -/

private theorem take_succ_getD {gs : List GateCode} {i : ℕ} (hi : i < gs.length) :
    gs.take (i + 1) = gs.take i ++ [gs.getD i default] := by
  rw [List.take_add_one, List.getD_eq_getElem _ _ hi, List.getElem?_eq_getElem hi]
  rfl

theorem base_succ {gs : List GateCode} {i : ℕ} (hi : i < gs.length) :
    base gs (i + 1) = base gs i + (qubits (gs.getD i default)).length := by
  simp [base, take_succ_getD hi, occurrences]

theorem base_length (gs : List GateCode) : base gs gs.length = (occurrences gs).length := by
  simp [base]

theorem base_le (gs : List GateCode) (i : ℕ) : base gs i ≤ (occurrences gs).length :=
  ((List.take_sublist i gs).flatMap qubits).length_le

theorem base_add_le {gs : List GateCode} {i : ℕ} (hi : i < gs.length) :
    base gs i + (qubits (gs.getD i default)).length ≤ (occurrences gs).length :=
  base_succ hi ▸ base_le gs (i + 1)

/-- The occurrence `k` of gate `i` is its qubit `k`. -/
theorem getD_occurrences {gs : List GateCode} {i k : ℕ} (hi : i < gs.length)
    (hk : k < (qubits (gs.getD i default)).length) :
    (occurrences gs).getD (base gs i + k) 0 = (qubits (gs.getD i default)).getD k 0 := by
  have hsplit : occurrences gs = occurrences (gs.take i) ++
      (qubits (gs.getD i default) ++ occurrences (gs.drop (i + 1))) := by
    conv_lhs => rw [← List.take_append_drop (i + 1) gs]
    simp [occurrences, take_succ_getD hi]
  rw [hsplit, List.getD_append_right _ _ _ _ (Nat.le_add_right (base gs i) k),
    base, Nat.add_sub_cancel_left, List.getD_append _ _ _ _ hk]

/-! ### Registers along the occurrences -/

/-- The register entering position `p`: each qubit holds the bit `y w` of its last occurrence `w`
before `p`, or its input bit `X j`. -/
private def reg (qs : List ℕ) (X y : ℕ → Bool) (p j : ℕ) : Bool :=
  match lastOcc qs j p with
  | none => X j
  | some w => y w

private theorem reg_succ (qs : List ℕ) (X y : ℕ → Bool) (p : ℕ) :
    reg qs X y (p + 1) = Function.update (reg qs X y p) (qs.getD p 0) (y p) :=
  funext fun j => by
    by_cases h : qs.getD p 0 = j
    · simp [← h, reg, lastOcc_succ]
    · simp only [reg, lastOcc_succ, h, ↓reduceIte, Function.update_of_ne (Ne.symm h)]

/-- Running through occurrences that hold the qubits `l` writes their bits to `l`. -/
private theorem reg_add (qs : List ℕ) (X y : ℕ → Bool) (l : List ℕ) (b : ℕ)
    (hl : ∀ k < l.length, qs.getD (b + k) 0 = l.getD k 0) :
    reg qs X y (b + l.length) =
      setQubits (reg qs X y b) l ((List.range l.length).map fun k => y (b + k)) := by
  induction l generalizing b with
  | nil => rfl
  | cons j l ih =>
    rw [List.length_cons, ← Nat.add_assoc, Nat.add_right_comm,
      ih (b + 1) fun k hk => by
        simpa [Nat.add_assoc, Nat.add_comm 1 k] using hl (k + 1) (Nat.succ_lt_succ hk),
      reg_succ, show qs.getD b 0 = j by simpa using hl 0 (by simp),
      List.range_succ_eq_map, List.map_cons, List.map_map, Nat.add_zero, setQubits_cons]
    simp [Function.comp_def, Nat.add_assoc, Nat.add_comm 1]

/-- The product of gate entries along a circuit run with occurrence bits `y` and input `X`. -/
private def gateProd {R : Type*} [Zero R] [One R] [Mul R] (neg : R) (gs : List GateCode)
    (X y : ℕ → Bool) : R :=
  ((List.range gs.length).map fun i => gateEntry neg (gs.getD i default)
    ((qubits (gs.getD i default)).map (reg (occurrences gs) X y (base gs i)))
    ((List.range (qubits (gs.getD i default)).length).map fun k => y (base gs i + k))).prod

/-- **The gates read the registers of the run.** The product of the gate entries over the global
occurrence numbering, with the inputs of each gate read from the register entering it, times `Φ`
of the final register, is the weight of the run. -/
private theorem prod_gateEntry_mul {R : Type*} [CommMonoidWithZero R] (neg : R)
    (gs : List GateCode) (X y : ℕ → Bool) (Φ : (ℕ → Bool) → R) :
    gateProd neg gs X y * Φ (reg (occurrences gs) X y (occurrences gs).length) =
      trajWeight neg gs X ((List.range (occurrences gs).length).map y) Φ := by
  set ys := (List.range (occurrences gs).length).map y
  suffices h : ∀ n i, i + n = gs.length → ((List.range' i n).map fun i =>
      gateEntry neg (gs.getD i default)
        ((qubits (gs.getD i default)).map (reg (occurrences gs) X y (base gs i)))
        ((List.range (qubits (gs.getD i default)).length).map fun k => y (base gs i + k))).prod *
      Φ (reg (occurrences gs) X y (occurrences gs).length) =
        trajWeight neg (gs.drop i) (reg (occurrences gs) X y (base gs i)) (ys.drop (base gs i)) Φ by
    simpa [gateProd, List.range_eq_range', base, occurrences,
      show ∀ qs, reg qs X y 0 = X from fun _ => rfl] using h gs.length 0 (zero_add _)
  intro n
  induction n with
  | zero =>
    rintro i rfl
    simp [trajWeight, base_length]
  | succ n ih =>
    intro i hi
    have hil : i < gs.length := by omega
    have htake : (ys.drop (base gs i)).take (qubits (gs.getD i default)).length =
        (List.range (qubits (gs.getD i default)).length).map fun k => y (base gs i + k) :=
      List.ext_getElem (by
        simp only [ys, List.length_take, List.length_drop, List.length_map, List.length_range,
          Nat.min_eq_left (Nat.le_sub_of_add_le' (base_add_le hil))]) fun _ _ _ => by simp [ys]
    rw [List.range'_succ, List.map_cons, List.prod_cons, mul_assoc, ih (i + 1) (by omega),
      List.drop_eq_getElem_cons hil, ← List.getD_eq_getElem _ default hil, trajWeight, htake,
      List.drop_drop, ← base_succ hil, ← reg_add _ _ _ _ _ fun _ => getD_occurrences hil,
      ← base_succ hil]

/-! ### Entries of the vertices -/

section Entries

variable {R : Type*} [Zero R] [One R]

/-- A gate vertex has at most twice as many ports as its gate has qubits. -/
theorem length_gatePorts_le (gs : List GateCode) (c i : ℕ) :
    (gatePorts gs c i).length ≤ 2 * (qubits (gs.getD i default)).length := by
  have := List.length_filterMap_le (inPort gs c (base gs i)) (qubits (gs.getD i default))
  simp only [gatePorts, List.length_append, List.length_map, List.length_range]
  omega

/-- **The entry of a gate vertex** when edge `e` carries `Z (e / 2)`: the tensor of the gate with
the bits of the segments `c N + u` as the bits of the occurrences `u`, the inputs read from the
register entering the gate. -/
private theorem entry_gateVertex (neg : R) (X : List Bool) (gs : List GateCode) (c i : ℕ)
    (hi : (qubits (gs.getD i default)).length ≤ 3) (Z : ℕ → Bool) :
    entry (gateVertex neg X gs c i).2 ((gateVertex neg X gs c i).1.map fun e => Z (e / 2)) =
      gateEntry neg (gs.getD i default)
        ((qubits (gs.getD i default)).map (reg (occurrences gs) (fun j => X.getD j false)
          (fun u => Z (c * (occurrences gs).length + u)) (base gs i)))
        ((List.range (qubits (gs.getD i default)).length).map
          fun k => Z (c * (occurrences gs).length + (base gs i + k))) := by
  rw [gateVertex, ← List.length_map (fun e => Z (e / 2)),
    entry_boundedTable _ (by simpa using (length_gatePorts_le gs c i).trans (by omega))]
  congr 1
  · refine List.map_congr_left fun j hj => ?_
    simp only [inBit, reg, inPort]
    cases hl : lastOcc (occurrences gs) j (base gs i) with
    | none => rfl
    | some w =>
      have hmem : 2 * (c * (occurrences gs).length + w) + 1 ∈ gatePorts gs c i :=
        List.mem_append_right _ (List.mem_filterMap.mpr ⟨j, hj, by simp [inPort, hl]⟩)
      simp [BitString.testBit_lsbValue, List.getD_eq_getElem?_getD, List.getElem?_idxOf hmem,
        show (2 * (c * (occurrences gs).length + w) + 1) / 2 =
          c * (occurrences gs).length + w by omega]
  · refine List.map_congr_left fun k hk => ?_
    rw [BitString.testBit_lsbValue, List.getD_eq_getElem?_getD, List.getElem?_map, gatePorts,
      List.getElem?_append_left (by simpa using List.mem_range.mp hk)]
    simp only [List.getElem?_map, List.getElem?_range (List.mem_range.mp hk), Option.map_some,
      Option.getD_some, Nat.mul_div_cancel_left _ Nat.zero_lt_two, Nat.add_assoc]

/-- The glue condition on the final bits `a` and `b` of the qubit `j` in the two copies: they are
equal, and one for a qubit of `S`. -/
private def GlueOK (S : List ℕ) (a b : Bool) (j : ℕ) : Prop := a = b ∧ (j ∈ S → a = true)

private instance (S : List ℕ) (a b : Bool) (j : ℕ) : Decidable (GlueOK S a b j) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- **The entry of a glue vertex** when edge `e` carries `Z (e / 2)`. -/
private theorem entry_glueVertex (S : List ℕ) (gs : List GateCode) (w : ℕ) (Z : ℕ → Bool) :
    entry (glueVertex S gs w : List ℕ × List R).2
        ((glueVertex S gs w : List ℕ × List R).1.map fun e => Z (e / 2)) =
      if (lastOcc (occurrences gs) ((occurrences gs).getD w 0) (occurrences gs).length = some w →
          GlueOK S (Z w) (Z ((occurrences gs).length + w)) ((occurrences gs).getD w 0))
        then (1 : R) else 0 := by
  dsimp only [glueVertex]
  by_cases hl :
      lastOcc (occurrences gs) ((occurrences gs).getD w 0) (occurrences gs).length = some w
  · simp only [hl, ↓reduceIte, List.map_cons, List.map_nil, true_implies,
      show ∀ m, (2 * m + 1) / 2 = m by omega]
    by_cases h0 : (occurrences gs).getD w 0 ∈ S
    · simp only [h0, ↓reduceIte, GlueOK, true_implies]
      cases Z w <;> cases Z ((occurrences gs).length + w) <;> rfl
    · simp only [h0, ↓reduceIte, GlueOK, entry_eqTable, false_implies, and_true]
  · simp only [hl, ↓reduceIte, false_implies]
    rfl

end Entries

/-! ### The final registers -/

/-- The condition of the glue and scalar vertices on the final registers `r` and `r'` of the two
copies. -/
private def FinalOK (S : List ℕ) (X : List Bool) (gs : List GateCode) (r r' : ℕ → Bool) : Prop :=
  (∀ w < (occurrences gs).length,
    lastOcc (occurrences gs) ((occurrences gs).getD w 0) (occurrences gs).length = some w →
      GlueOK S (r ((occurrences gs).getD w 0)) (r' ((occurrences gs).getD w 0))
        ((occurrences gs).getD w 0)) ∧
    ∀ j ∈ S, j ∈ occurrences gs ∨ X.getD j false = true

private instance (S : List ℕ) (X : List Bool) (gs : List GateCode) (r r' : ℕ → Bool) :
    Decidable (FinalOK S X gs r r') :=
  inferInstanceAs (Decidable (_ ∧ _))

private theorem mem_iff_getD (qs : List ℕ) (j : ℕ) :
    j ∈ qs ↔ ∃ w < qs.length, qs.getD w 0 = j :=
  List.mem_iff_getElem.trans
    ⟨fun ⟨w, hw, h⟩ => ⟨w, hw, (List.getD_eq_getElem _ _ hw).trans h⟩,
      fun ⟨w, hw, h⟩ => ⟨w, hw, (List.getD_eq_getElem _ _ hw).symm.trans h⟩⟩

/-- **The glue condition on two final registers** that agree with the input register off the
touched qubits: the registers are equal and every qubit of `S` is one. -/
private theorem finalOK_iff (S : List ℕ) (X : List Bool) (gs : List GateCode) {s s' : List Bool}
    (hs : s.length = X.length) (hs' : s'.length = X.length)
    (hu : ∀ j ∉ occurrences gs, s.getD j false = X.getD j false)
    (hu' : ∀ j ∉ occurrences gs, s'.getD j false = X.getD j false) :
    FinalOK S X gs (fun j => s.getD j false) (fun j => s'.getD j false) ↔
      s = s' ∧ ∀ j ∈ S, s.getD j false = true := by
  set qs := occurrences gs
  refine ⟨fun ⟨hglue, hS⟩ => ?_, fun ⟨h, hs1⟩ => h ▸ ⟨fun _ _ _ => ⟨rfl, hs1 _⟩, fun j hj =>
    if h : j ∈ qs then Or.inl h else Or.inr ((hu j h).symm.trans (hs1 j hj))⟩⟩
  have heq {j : ℕ} (hj : j ∈ qs) : GlueOK S (s.getD j false) (s'.getD j false) j := by
    cases hl : lastOcc qs j qs.length with
    | none => exact absurd ((mem_iff_getD qs j).mp hj) fun ⟨w, hw, hwj⟩ =>
        lastOcc_eq_none.mp hl w hw hwj
    | some w =>
      obtain ⟨hw, rfl, -⟩ := lastOcc_eq_some hl
      exact hglue w hw hl
  refine ⟨List.ext_getElem (hs.trans hs'.symm) fun j h₁ h₂ => ?_, fun j hj =>
    if h : j ∈ qs then (heq h).2 hj else (hu j h).symm ▸ (hS j hj).resolve_left h⟩
  simpa only [List.getD_eq_getElem _ _ h₁, List.getD_eq_getElem _ _ h₂] using
    (if hj : j ∈ qs then (heq hj).1 else (hu j hj).trans (hu' j hj).symm)

/-! ### The contraction -/

/-- A sum over the bit strings of length `2 N` splits into its two halves. -/
private theorem sum_pair {M : Type*} [AddCommMonoid M] (N : ℕ) (G : (ℕ → Bool) → M) :
    ∑ y : Fin (2 * N) → Bool, G (fun i => if h : i < 2 * N then y ⟨i, h⟩ else false) =
      ∑ a : Fin N → Bool, ∑ b : Fin N → Bool,
        G (fun i => (List.ofFn a ++ List.ofFn b).getD i false) := by
  rw [← (Equiv.arrowCongr (finCongr (two_mul N).symm) (Equiv.refl Bool)).sum_comp,
    ← BitString.sum_ofFn_append N N fun w => G fun i => w.getD i false]
  refine Finset.sum_congr rfl fun y _ => congrArg G (funext fun i => ?_)
  by_cases h : i < N + N <;> simp [List.getD_eq_getElem?_getD, two_mul, h]

private abbrev rowVertices {R : Type*} [Zero R] [One R] (neg : R) (S : List ℕ) (X : List Bool)
    (gs : List GateCode) : List (List ℕ × List R) :=
  (List.range gs.length).map (gateVertex neg X gs 0) ++
    (List.range gs.length).map (gateVertex neg X gs 1) ++
    (List.range (occurrences gs).length).map (glueVertex S gs) ++ [scalarVertex S X gs]

/-- The product of the row vertex entries of `network` on `a ++ b` equals the nested
trajectory weight weighted by `FinalOK`. -/
private theorem prod_rowVertices_network {R : Type*} [CommRing R] (S : List ℕ) (X : List Bool)
    (gs : List GateCode) (hgs : ∀ g ∈ gs, (qubits g).length ≤ 3)
    (a b : Fin (occurrences gs).length → Bool) :
    ((rowVertices (-1 : R) S X gs).map
      fun v => entry v.2 (v.1.map fun e => (List.ofFn a ++ List.ofFn b).getD (e / 2) false)).prod =
      trajWeight (-1) gs (fun j => X.getD j false) (List.ofFn a) fun r0 =>
        trajWeight (-1) gs (fun j => X.getD j false) (List.ofFn b) fun r1 =>
          if FinalOK S X gs r0 r1 then 1 else 0 := by
  set Z : ℕ → Bool := fun i => (List.ofFn a ++ List.ofFn b).getD i false
  change ((rowVertices (-1 : R) S X gs).map
    fun v => entry v.2 (v.1.map fun e => Z (e / 2))).prod = _
  have hP (c : ℕ) : ((List.range gs.length).map fun i => entry (gateVertex (-1 : R) X gs c i).2
      ((gateVertex (-1 : R) X gs c i).1.map fun e => Z (e / 2))).prod =
        gateProd (-1) gs (fun j => X.getD j false) (fun u => Z (c * (occurrences gs).length + u)) :=
    congrArg List.prod (List.map_congr_left fun i hi =>
      entry_gateVertex _ X gs c i (hgs _ (List.getD_mem default (List.mem_range.mp hi))) Z)
  have hL :
      (List.range (occurrences gs).length).map (fun u => Z (0 * (occurrences gs).length + u)) =
      List.ofFn a := List.ext_getElem (by simp) fun _ _ h => by
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, Z, List.getD_ofFn_append,
      Nat.zero_mul, Nat.zero_add, List.length_ofFn ▸ h, ↓reduceDIte]
  have hR :
      (List.range (occurrences gs).length).map (fun u => Z (1 * (occurrences gs).length + u)) =
      List.ofFn b := List.ext_getElem (by simp) fun _ _ h => by
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, Z, List.getD_ofFn_append,
      Nat.one_mul, Nat.not_lt.mpr (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
      List.length_ofFn ▸ h, ↓reduceDIte]
  conv_rhs =>
    rw [← hL, ← prod_gateEntry_mul _ gs _ _ fun r0 =>
        trajWeight (-1) gs _ (List.ofFn b) fun r1 => if FinalOK S X gs r0 r1 then (1 : R) else 0,
      ← hR, ← prod_gateEntry_mul _ gs _ _ fun r1 => if FinalOK S X gs _ r1 then (1 : R) else 0]
  simp only [rowVertices, List.map_append, List.prod_append, List.map_map, Function.comp_def,
    hP, entry_glueVertex, List.prod_map_boole, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, List.mem_range]
  rw [show entry (scalarVertex S X gs : List ℕ × List R).2 ((scalarVertex S X gs).1.map
        fun e => Z (e / 2)) = if ∀ j ∈ S, j ∈ occurrences gs ∨ X.getD j false = true then 1 else 0
        from rfl, mul_assoc, mul_assoc]
  congr 2
  rw [ite_mul, one_mul, zero_mul, ← ite_and]
  exact (if_congr (and_congr_left' (forall_congr' fun _ => imp_congr_right fun _ =>
    imp_congr_right fun hl => by
      simp only [reg, hl, Nat.zero_mul, Nat.zero_add, Nat.one_mul])) rfl rfl).symm

/-- **The contraction of the network is the projected gap.** With `-1` as the Hadamard sign, over
any commutative ring, the contraction of the network of well-formed gate codes with the measured
qubits `S` on the input register `X` is `onesGap S gs X`; for `S = [0]` it is the acceptance gap
`Cslib.Quantum.acceptGap`. -/
theorem contraction_network {R : Type*} [CommRing R] (S : List ℕ) (X : List Bool)
    (gs : List GateCode) (hgs : ∀ g ∈ gs, g.WellFormed X.length) :
    (network (-1 : R) S X gs).2.contraction = (onesGap S gs X : R) := by
  change contraction (⟨2 * (2 * (occurrences gs).length),
    rowVertices (-1 : R) S X gs ++ (List.range (2 * (occurrences gs).length)).map fun w =>
      ([2 * w, 2 * w + 1], eqTable)⟩ : ExplicitTensorNetwork R) = _
  rw [contraction_append_pairs]
  refine (sum_pair (occurrences gs).length fun Z => ((rowVertices (-1 : R) S X gs).map
    fun v => entry v.2 (v.1.map fun e => Z (e / 2))).prod).trans ?_
  have hC (Φ : (ℕ → Bool) → R) := (one_mul _).symm.trans (sgn_mul_sum_trajWeight gs X hgs false Φ)
  simp_rw [prod_rowVertices_network S X gs (fun g hg => (hgs g hg).length_qubits_le),
    ← trajWeight_sum, hC]
  rw [onesGap, Int.cast_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [Int.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun π' _ => ?_
  have hu (π' : Fin (hadamardCount gs) → Bool) (j : ℕ) (hj : j ∉ occurrences gs) :=
    getD_foldl_pathStep_of_forall_ne gs (j := j)
      (fun ⟨_, _, _⟩ hg h => hj (List.mem_flatMap.mpr ⟨_, hg, h ▸ List.mem_cons_self⟩))
      X (List.ofFn π') false
  simp only [finalOK_iff S X gs (length_foldl_pathStep _ _ _ _) (length_foldl_pathStep _ _ _ _)
    (hu π) (hu π'), onesTerm, pathRun, List.all_eq_true]
  by_cases hc : (gs.foldl pathStep (X, List.ofFn π, false)).1 =
      (gs.foldl pathStep (X, List.ofFn π', false)).1 ∧
    ∀ j ∈ S, (gs.foldl pathStep (X, List.ofFn π, false)).1.getD j false = true
  · rw [ite_eq_left hc, ite_eq_left hc, mul_one, ← sgn_xor]
    simp [sgn]
  · rw [ite_eq_right hc, ite_eq_right hc, mul_zero, mul_zero, Int.cast_zero]

/-! ### Residues of the contraction over `ℕ` -/

/-- **Mapping the tables maps the Hadamard sign.** -/
theorem network_mapTables {R R' : Type*} [CommSemiring R] [CommSemiring R'] (ψ : R →+* R')
    (neg : R) (S : List ℕ) (X : List Bool) (gs : List GateCode) :
    (network neg S X gs).2.mapTables ψ = (network (ψ neg) S X gs).2 := by
  have hgate (c i : ℕ) : (fun v : List ℕ × List R => (v.1, v.2.map ψ)) (gateVertex neg X gs c i) =
      gateVertex (ψ neg) X gs c i := by
    simp [gateVertex, boundedTable, Function.comp_def, gateEntry, apply_ite ψ]
  have hglue (w : ℕ) : (fun v : List ℕ × List R => (v.1, v.2.map ψ)) (glueVertex S gs w) =
      glueVertex S gs w := by
    dsimp only [glueVertex]
    split_ifs <;> simp [acceptTable, eqTable]
  simp [network, ExplicitTensorNetwork.mapTables, Function.comp_def, hgate, hglue,
    scalarVertex, eqTable, apply_ite ψ]

/-- **The residue of the contraction over `ℕ` is the projected gap.** With `2 ^ P - 1`, which is
`-1` modulo `2 ^ P`, as the Hadamard sign, and `P` larger than the number of Hadamard gates, the
contraction of the network of well-formed gate codes with the measured qubits `S` on the input
register `X`, reduced modulo `2 ^ P`, is the projected gap. -/
theorem contraction_network_mod (S : List ℕ) (X : List Bool) (gs : List GateCode)
    (hgs : ∀ g ∈ gs, g.WellFormed X.length) {P : ℕ} (hP : hadamardCount gs < P) :
    (network (2 ^ P - 1 : ℕ) S X gs).2.contraction % 2 ^ P = (onesGap S gs X).toNat := by
  obtain ⟨h0, h1⟩ := onesGap_nonneg_and_le S gs hgs
  have hcast : ((network (2 ^ P - 1 : ℕ) S X gs).2.contraction : ZMod (2 ^ P)) =
      ((onesGap S gs X).toNat : ZMod (2 ^ P)) := by
    rw [← Nat.coe_castRingHom, ExplicitTensorNetwork.map_contraction, network_mapTables,
      Nat.coe_castRingHom, ZMod.natCast_self_sub_one (2 ^ P), contraction_network S X gs hgs,
      ← Int.toNat_of_nonneg h0]
    simp
  rw [(ZMod.natCast_eq_natCast_iff' ..).1 hcast, Nat.mod_eq_of_lt
    ((Int.toNat_le.mpr (by exact_mod_cast h1)).trans_lt (Nat.pow_lt_pow_right (by norm_num) hP))]

/-! ### Sizes -/

/-- Every gate has at least one and at most three occurrences. -/
theorem length_le_length_occurrences (gs : List GateCode) :
    gs.length ≤ (occurrences gs).length := by
  induction gs with
  | nil => exact le_rfl
  | cons g gs ih =>
    simp only [occurrences_cons, qubits, List.length_append, List.length_cons]
    omega

theorem length_occurrences_le {m : ℕ} {gs : List GateCode} (hgs : ∀ g ∈ gs, g.WellFormed m) :
    (occurrences gs).length ≤ 3 * gs.length := by
  induction gs with
  | nil => exact le_rfl
  | cons g gs ih =>
    have := (hgs g List.mem_cons_self).length_qubits_le
    have := ih fun _ hg => hgs _ (List.mem_cons_of_mem _ hg)
    simp only [occurrences_cons, List.length_append, List.length_cons]
    omega

variable {R : Type*} [Zero R] [One R]

@[simp] theorem fst_network (neg : R) (S : List ℕ) (X : List Bool) (gs : List GateCode) :
    (network neg S X gs).1 = 2 * gs.length + (occurrences gs).length + 1 := rfl

/-- **Four edges per occurrence.** -/
@[simp] theorem numEdges_network (neg : R) (S : List ℕ) (X : List Bool) (gs : List GateCode) :
    (network neg S X gs).2.numEdges = 2 * (2 * (occurrences gs).length) := rfl

theorem vertices_network (neg : R) (S : List ℕ) (X : List Bool) (gs : List GateCode) :
    (network neg S X gs).2.vertices =
      (List.range gs.length).map (gateVertex neg X gs 0) ++
        (List.range gs.length).map (gateVertex neg X gs 1) ++
        (List.range (occurrences gs).length).map (glueVertex S gs) ++ [scalarVertex S X gs] ++
      (List.range (2 * (occurrences gs).length)).map fun w => ([2 * w, 2 * w + 1], eqTable) := rfl

private theorem length_rowVertices (neg : R) (S : List ℕ) (X : List Bool) (gs : List GateCode) :
    (rowVertices neg S X gs).length = (network neg S X gs).1 := by
  simp only [rowVertices, fst_network, List.length_append, List.length_map, List.length_range,
    List.length_singleton]
  omega

@[simp] theorem length_vertices_network (neg : R) (S : List ℕ) (X : List Bool)
    (gs : List GateCode) :
    (network neg S X gs).2.vertices.length =
      2 * gs.length + 3 * (occurrences gs).length + 1 := by
  rw [vertices_network, List.length_append, length_rowVertices, fst_network, List.length_map,
    List.length_range]
  omega

/-- Eliminate a universal property over all vertices of `network`: gate vertices in both copies,
glue vertices, the scalar vertex, and segment vertices. -/
private theorem forall_mem_vertices_network {neg : R} {S : List ℕ} {X : List Bool}
    {gs : List GateCode} {P : List ℕ × List R → Prop}
    (hgate : ∀ c < 2, ∀ i < gs.length, P (gateVertex neg X gs c i))
    (hglue : ∀ w < (occurrences gs).length, P (glueVertex S gs w))
    (hscalar : P (scalarVertex S X gs))
    (hseg : ∀ w < 2 * (occurrences gs).length, P ([2 * w, 2 * w + 1], eqTable)) :
    ∀ v ∈ (network neg S X gs).2.vertices, P v := fun v hv => by
  simp only [vertices_network, List.mem_append, List.mem_map, List.mem_range,
    List.mem_singleton] at hv
  rcases hv with (((⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨w, hw, rfl⟩) | rfl) | ⟨w, hw, rfl⟩
  exacts [hgate 0 (by omega) i hi, hgate 1 (by omega) i hi, hglue w hw, hscalar, hseg w hw]

/-- **Degree at most six**: a gate vertex has at most two ports per qubit, and the other vertices
at most two ports. -/
theorem maxDegree_network_le (neg : R) (S : List ℕ) (X : List Bool) {gs : List GateCode}
    (hgs : ∀ g ∈ gs, (qubits g).length ≤ 3) : (network neg S X gs).2.maxDegree ≤ 6 :=
  (ExplicitTensorNetwork.maxDegree_le_iff _).mpr <| forall_mem_vertices_network
    (fun c _ i hi => (length_gatePorts_le gs c i).trans <|
      Nat.mul_le_mul_left 2 (hgs _ (List.getD_mem default hi)))
    (fun _ _ => by
      dsimp only [glueVertex]
      split_ifs <;> simp) (by simp [scalarVertex]) (fun _ _ => by simp)

/-- **Full tables**: every table lists `2 ^ (number of ports)` entries. -/
theorem length_table_network (neg : R) (S : List ℕ) (X : List Bool) {gs : List GateCode}
    (hgs : ∀ g ∈ gs, (qubits g).length ≤ 3) :
    ∀ v ∈ (network neg S X gs).2.vertices, v.2.length = 2 ^ v.1.length :=
  forall_mem_vertices_network
    (fun c _ i hi => length_boundedTable _ ((length_gatePorts_le gs c i).trans
      (Nat.mul_le_mul_left 2 (hgs _ (List.getD_mem default hi)))))
    (fun _ _ => by
      dsimp only [glueVertex]
      split_ifs <;> rfl) rfl (fun _ _ => rfl)

/-! ### The bipartition -/

theorem base_mono (gs : List GateCode) {i i' : ℕ} (h : i ≤ i') : base gs i ≤ base gs i' := by
  rw [base, base, ← List.take_append_drop i (gs.take i'), List.take_take, Nat.min_eq_left h,
    occurrences, occurrences, List.flatMap_append, List.length_append]
  exact Nat.le_add_right _ _

/-- **The gate of an occurrence**: every occurrence lies in one gate. -/
theorem exists_base_le_lt {gs : List GateCode} {p : ℕ} (hp : p < (occurrences gs).length) :
    ∃ i < gs.length, base gs i ≤ p ∧ p < base gs (i + 1) := by
  classical
  have hpos : 0 < gs.length := List.length_pos_iff.2 fun h => by simp [h, occurrences] at hp
  have hex : ∃ i, p < base gs (i + 1) ∧ i < gs.length :=
    ⟨gs.length - 1, by rwa [Nat.sub_add_cancel hpos, base_length], by omega⟩
  refine ⟨Nat.find hex, (Nat.find_spec hex).2, ?_, (Nat.find_spec hex).1⟩
  rcases h : Nat.find hex with _ | i
  · exact Nat.zero_le p
  · exact not_lt.mp fun hp' => Nat.find_min hex (by omega) ⟨hp', by grind [(Nat.find_spec hex).2]⟩

theorem eq_of_base_le_lt {gs : List GateCode} {p i i' : ℕ} (h1 : base gs i ≤ p)
    (h2 : p < base gs (i + 1)) (h1' : base gs i' ≤ p) (h2' : p < base gs (i' + 1)) : i = i' := by
  by_contra! h
  obtain h | h := h.lt_or_gt <;> have := base_mono gs (show _ + 1 ≤ _ from h) <;> omega

/-- Gate `i` holds the qubit `q` exactly when one of its occurrences does. -/
theorem mem_qubits_iff {gs : List GateCode} {i : ℕ} (hi : i < gs.length) (q : ℕ) :
    q ∈ qubits (gs.getD i default) ↔
      ∃ k < (qubits (gs.getD i default)).length, (occurrences gs).getD (base gs i + k) 0 = q := by
  rw [mem_iff_getD]
  exact exists_congr fun k => and_congr_right fun hk => by rw [getD_occurrences hi hk]

/-- **The reader of a link edge.** Let `u` be an occurrence of the qubit `q`. If `u` is the last
occurrence of `q`, no gate reads `q` from `u`; otherwise exactly one gate does, the gate of the
next occurrence of `q`. -/
theorem sum_readers {gs : List GateCode} (hnd : ∀ g ∈ gs, (qubits g).Nodup) {u : ℕ}
    (hu : u < (occurrences gs).length) :
    ((List.range gs.length).map fun i =>
        if (occurrences gs).getD u 0 ∈ qubits (gs.getD i default) ∧
          lastOcc (occurrences gs) ((occurrences gs).getD u 0) (base gs i) = some u
        then (1 : ℕ) else 0).sum +
      (if lastOcc (occurrences gs) ((occurrences gs).getD u 0) (occurrences gs).length = some u
        then 1 else 0) = 1 := by
  classical
  set qs := occurrences gs
  set q := qs.getD u 0
  by_cases hlast : lastOcc qs q qs.length = some u
  · rw [ite_eq_left hlast, List.map_congr_left fun i hi => ite_eq_right fun ⟨hq, hl⟩ => by
      obtain ⟨k, hk, hkq⟩ := (mem_qubits_iff (List.mem_range.mp hi) q).mp hq
      exact (lastOcc_eq_some hlast).2.2 (base gs i + k)
        (by grind [(lastOcc_eq_some hl).1]) (by grind [base_add_le (List.mem_range.mp hi)]) hkq]
    simp
  · rw [ite_eq_right hlast, Nat.add_zero]
    have hex : ∃ p, u < p ∧ p < qs.length ∧ qs.getD p 0 = q :=
      by_contra fun h => hlast (lastOcc_eq_some_of hu rfl fun w h1 h2 h3 => h ⟨w, h1, h2, h3⟩)
    set p₀ := Nat.find hex
    obtain ⟨hup, hpN, hpq⟩ := Nat.find_spec hex
    obtain ⟨i₀, hi₀, hb₀, hb₀'⟩ := exists_base_le_lt hpN
    have hiff : ∀ i < gs.length,
        (q ∈ qubits (gs.getD i default) ∧ lastOcc qs q (base gs i) = some u) ↔ i = i₀ := by
      intro i hi
      refine ⟨fun ⟨hq, hl⟩ => ?_, ?_⟩
      · obtain ⟨k, hk, hkq⟩ := (mem_qubits_iff hi q).mp hq
        obtain ⟨hub, -, hnext⟩ := lastOcc_eq_some hl
        exact eq_of_base_le_lt (not_lt.mp fun h => hnext p₀ hup h hpq)
          (by grind [base_succ hi, Nat.find_min' hex
            ⟨by omega, (Nat.add_lt_add_left hk _).trans_le (base_add_le hi), hkq⟩]) hb₀ hb₀'
      · rintro rfl
        have hk : p₀ - base gs i < (qubits (gs.getD i default)).length := by
          grind [base_succ hi₀]
        have hub : u < base gs i := not_le.mp fun h => by
          have := List.getD_inj_of_nodup (hnd _ (List.getD_mem default hi₀)) 0
            (i := u - base gs i) (by omega) hk
            (by rw [← getD_occurrences hi₀ (by omega), ← getD_occurrences hi₀ hk,
              Nat.add_sub_cancel' h, Nat.add_sub_cancel' hb₀, hpq])
          omega
        exact ⟨(mem_qubits_iff hi₀ q).mpr ⟨p₀ - base gs i, hk, Nat.add_sub_cancel' hb₀ ▸ hpq⟩,
          lastOcc_eq_some_of hub rfl fun w h1 h2 h3 =>
            Nat.find_min hex (by omega) ⟨h1, by omega, h3⟩⟩
    rw [List.map_congr_left fun i hi => if_congr (hiff i (List.mem_range.mp hi)) rfl rfl,
      List.sum_map_range_ite_eq, ite_eq_left hi₀]

/-- A gate whose qubits are distinct has distinct ports: the out edges are distinct and even, and
the input ports are distinct and odd, since distinct qubits have distinct last occurrences. -/
theorem nodup_gatePorts (gs : List GateCode) (c i : ℕ) (hnd : (qubits (gs.getD i default)).Nodup) :
    (gatePorts gs c i).Nodup := by
  rw [gatePorts, List.nodup_append]
  refine ⟨List.nodup_range.map fun _ _ h => by omega, hnd.filterMap fun _ _ _ hj hj' => ?_,
    fun _ ha _ hb => ?_⟩
  · rcases Option.map_eq_some_iff.mp hj with ⟨w, hw, rfl⟩
    rcases Option.map_eq_some_iff.mp hj' with ⟨w', hw', he⟩
    exact (lastOcc_eq_some hw).2.1.symm.trans ((show w' = w by omega) ▸ (lastOcc_eq_some hw').2.1)
  · simp only [List.mem_map, List.mem_filterMap, inPort, Option.map_eq_some_iff] at ha hb
    rcases ha with ⟨_, _, rfl⟩
    rcases hb with ⟨_, _, _, _, rfl⟩
    omega

private theorem mem_gatePorts {gs : List GateCode} {c i e : ℕ} :
    e ∈ gatePorts gs c i ↔
      (∃ k < (qubits (gs.getD i default)).length,
        2 * (c * (occurrences gs).length + base gs i + k) = e) ∨
      ∃ j ∈ qubits (gs.getD i default), ∃ w, lastOcc (occurrences gs) j (base gs i) = some w ∧
        2 * (c * (occurrences gs).length + w) + 1 = e := by
  simp only [gatePorts, List.mem_append, List.mem_map, List.mem_range, List.mem_filterMap, inPort,
    Option.map_eq_some_iff]

/-- The out edge of occurrence `u` in copy `c` is a port of gate `i` in copy `c'` exactly when
`c' = c` and `u` is an occurrence of gate `i`. -/
private theorem count_gatePorts_out {gs : List GateCode} {i : ℕ} (hi : i < gs.length)
    (hnd : (qubits (gs.getD i default)).Nodup) {c c' u : ℕ} (hc : c < 2) (hc' : c' < 2)
    (hu : u < (occurrences gs).length) :
    (gatePorts gs c' i).count (2 * (c * (occurrences gs).length + u)) =
      if c' = c ∧ base gs i ≤ u ∧ u < base gs (i + 1) then 1 else 0 := by
  rw [List.Nodup.count (nodup_gatePorts gs c' i hnd)]
  refine if_congr ?_ rfl rfl
  rw [mem_gatePorts, base_succ hi]
  refine ⟨?_, fun ⟨h1, h2, h3⟩ => Or.inl ⟨u - base gs i, by omega, h1 ▸ by omega⟩⟩
  rintro (⟨k, hk', he⟩ | ⟨_, -, _, -, he⟩)
  · have hbk : base gs i + k < (occurrences gs).length := by grind [base_add_le hi]
    have ⟨rfl, _⟩ : c' = c ∧ base gs i + k = u := by
      interval_cases c <;> interval_cases c' <;> omega
    exact ⟨rfl, by omega, by omega⟩
  · omega

/-- The link edge of occurrence `u` in copy `c` is a port of gate `i` in copy `c'` exactly when
`c' = c` and gate `i` reads the qubit of `u` from `u`. -/
private theorem count_gatePorts_link {gs : List GateCode} (i : ℕ)
    (hnd : (qubits (gs.getD i default)).Nodup) {c c' u : ℕ} (hc : c < 2) (hc' : c' < 2)
    (hu : u < (occurrences gs).length) :
    (gatePorts gs c' i).count (2 * (c * (occurrences gs).length + u) + 1) =
      if c' = c ∧ ((occurrences gs).getD u 0 ∈ qubits (gs.getD i default) ∧
          lastOcc (occurrences gs) ((occurrences gs).getD u 0) (base gs i) = some u)
        then 1 else 0 := by
  rw [List.Nodup.count (nodup_gatePorts gs c' i hnd)]
  refine if_congr ?_ rfl rfl
  rw [mem_gatePorts]
  refine ⟨?_, fun ⟨h1, h2, h3⟩ => Or.inr ⟨_, h2, u, h3, by rw [h1]⟩⟩
  rintro (⟨_, -, he⟩ | ⟨j, hj, w, hw, he⟩)
  · omega
  · obtain ⟨h1, h2, -⟩ := lastOcc_eq_some hw
    have hwN : w < (occurrences gs).length := lt_of_lt_of_le h1 (base_le gs i)
    have ⟨rfl, rfl⟩ : c' = c ∧ w = u := by
      interval_cases c <;> interval_cases c' <;> omega
    exact ⟨rfl, h2 ▸ hj, h2 ▸ hw⟩

/-- The glue vertices have only link edges among their ports. -/
private theorem count_glueVertex_out (S : List ℕ) (gs : List GateCode) (w v : ℕ) :
    (glueVertex S gs w : List ℕ × List R).1.count (2 * v) = 0 := by
  grind [glueVertex]

/-- The link edge of occurrence `u` in copy `c` is a port of the glue vertex of `w` exactly when
`w = u` is the last occurrence of its qubit. -/
private theorem count_glueVertex_link (S : List ℕ) (gs : List GateCode) {w c u : ℕ}
    (hw : w < (occurrences gs).length) (hc : c < 2) (hu : u < (occurrences gs).length) :
    (glueVertex S gs w : List ℕ × List R).1.count (2 * (c * (occurrences gs).length + u) + 1) =
      if lastOcc (occurrences gs) ((occurrences gs).getD u 0) (occurrences gs).length = some u ∧
        w = u then 1 else 0 := by
  interval_cases c <;> grind [glueVertex]

/-- Summing edge occurrences over both copies of the gate vertices selects the matching copy. -/
private theorem sum_copies_gatePorts {gs : List GateCode} {P : ℕ → Prop} [DecidablePred P]
    {c e : ℕ} (hc : c < 2)
    (hcount : ∀ c' < 2, ∀ i < gs.length,
      (gatePorts gs c' i).count e = if c' = c ∧ P i then 1 else 0) :
    ((List.range gs.length).map fun i => (gatePorts gs 0 i).count e).sum +
      ((List.range gs.length).map fun i => (gatePorts gs 1 i).count e).sum =
      ((List.range gs.length).map fun i => if P i then 1 else 0).sum := by
  rw [List.map_congr_left fun i hi => hcount 0 (by omega) i (List.mem_range.mp hi),
    List.map_congr_left fun i hi => hcount 1 (by omega) i (List.mem_range.mp hi),
    List.sum_map_ite_and, List.sum_map_ite_and]
  interval_cases c <;> simp

/-- **The network is rows-first bipartite** with the gate, glue and scalar vertices as rows, when
the qubits of every gate are distinct. -/
theorem isRowsFirstBipartite_network (neg : R) (S : List ℕ) (X : List Bool) {gs : List GateCode}
    (hnd : ∀ g ∈ gs, (qubits g).Nodup) :
    (network neg S X gs).2.IsRowsFirstBipartite (network neg S X gs).1 := by
  have hnd' {i : ℕ} (hi : i < gs.length) : (qubits (gs.getD i default)).Nodup :=
    hnd _ (List.getD_mem default hi)
  refine ⟨forall_mem_vertices_network (fun c hc i hi p hp => ?_)
      (fun _ hw _ hp => by grind [glueVertex, numEdges_network])
      (fun _ hp => by simp [scalarVertex] at hp)
      (fun _ hw _ hp => by grind [numEdges_network]),
    fun e he => ⟨?_, ?_⟩⟩
  · simp only [gateVertex, numEdges_network] at hp ⊢
    rcases mem_gatePorts.mp hp with ⟨k, hk, rfl⟩ | ⟨_, -, w, hw, rfl⟩
    · interval_cases c <;> grind [base_add_le hi]
    · interval_cases c <;> grind [(lastOcc_eq_some hw).1, base_le gs i]
  · simp only [numEdges_network] at he
    obtain ⟨c, u, r, hc, hu, hr, rfl⟩ : ∃ c u r, c < 2 ∧ u < (occurrences gs).length ∧ r < 2 ∧
        e = 2 * (c * (occurrences gs).length + u) + r :=
      if h : e / 2 < (occurrences gs).length then ⟨0, e / 2, e % 2, by omega, h, by omega, by omega⟩
      else ⟨1, e / 2 - (occurrences gs).length, e % 2, by omega, by omega, by omega, by omega⟩
    rw [vertices_network, List.take_left' (length_rowVertices neg S X gs)]
    simp only [List.map_append, List.sum_append, List.map_map, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Function.comp_def, gateVertex, scalarVertex, List.count_nil,
      Nat.add_zero]
    interval_cases r
    · simp only [Nat.add_zero, count_glueVertex_out, List.map_const', List.sum_replicate,
        smul_eq_mul, Nat.mul_zero]
      obtain ⟨i₀, hi₀, h1, h2⟩ := exists_base_le_lt hu
      rw [sum_copies_gatePorts hc fun _ hc' _ hi => count_gatePorts_out hi (hnd' hi) hc hc' hu,
        List.map_congr_left fun _ _ => if_congr
          ⟨fun h => eq_of_base_le_lt h.1 h.2 h1 h2, fun h => h ▸ ⟨h1, h2⟩⟩ rfl rfl,
        List.sum_map_range_ite_eq, ite_eq_left hi₀]
    · rw [sum_copies_gatePorts hc fun _ hc' _ hi => count_gatePorts_link _ (hnd' hi) hc hc' hu,
        List.map_congr_left fun _ hw => count_glueVertex_link S gs (List.mem_range.mp hw) hc hu,
        List.sum_map_ite_and, List.sum_map_range_ite_eq, ite_eq_left hu]
      exact sum_readers hnd hu
  · rw [vertices_network, List.drop_left' (length_rowVertices neg S X gs)]
    simp only [numEdges_network, List.map_map, Function.comp_def] at he ⊢
    rw [List.map_congr_left fun w _ =>
          show ([2 * w, 2 * w + 1] : List ℕ).count e = if w = e / 2 then 1 else 0 by grind,
      List.sum_map_range_ite_eq, ite_eq_left (by omega)]

end Cslib.Quantum.PathNetwork
