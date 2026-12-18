/-
Copyright (c) 2026 Matthew Doty, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Electrical.PortWiring.GroundReferenced
import CslibFrontier.Languages.Electrical.PortWiring.TwoPort
import CslibFrontier.Languages.Electrical.LosslessModes

/-!
# Direct rational certificate check for Brune's condition

Defines `Text.Decomposition.residualRow`, `Text.Decomposition.checkPaired`, and the generator
`Text.Decomposition.pairedCert`, and proves `Text.Decomposition.paired_of_checkPaired`: if
`checkPaired` accepts a multiplier certificate over `ℚ`, the wiring satisfies
`Text.Decomposition.Paired` at zero input.

**The dynamic certificate** (`Text.Decomposition.checkPhasorPaired`) checks Brune's condition at
every complex frequency at once (`Text.Decomposition.phasorPaired_of_checkPhasorPaired`). The
phasor solutions of the joined netlist with its ports driven, at `s`, are in the kernel of the
pencil `s E - F` of its modified nodal equations (with zero input). For each row `c` of a
circulating current the certificate is a chain of multiplier vectors `w₀, …, w_d` over `ℚ` with

  `-w₀ F = c`,  `w_k F = w_{k-1} E` (`1 ≤ k ≤ d`),  `w_d E = 0`,

so that the polynomial multiplier `w (s) = Σ_k s^k w_k` satisfies `w (s) (s E - F) = c` at every
`s`, and `c z = w (s) (s E - F) z = 0` on the kernel. Stacked as the rows of a matrix `W`, the
conditions read `W F = Z W E - e₀ c` with `Z` the shift and `w_d E = 0`: the left (row) form of the
certificate `A V = V H`, `B = V G`, `C V = 0` of cslib-community/cslib-frontier#9014, an invariant
subspace on which the circulating current vanishes. The left form is used because the ports are
unknowns of the joined netlist (there is no input map `B` to start a reachable subspace from),
and because it covers every `s`, including the natural frequencies of the joined netlist, where
the pencil is singular. Checking a chain is a pass over the entries of `E` and `F` per multiplier
vector; as at DC the cost that matters is the size of the rationals, and the chains of a large
netlist should be sparse and checked per subcircuit. The generator
`Text.Decomposition.phasorPairedCert` (untrusted) solves for chains of a given length.

Clients: two RC sections in cascade, where the check accepts the generated chains and the phasor
port behaviour is the cascade of the sections' at every `s`; a series RC and a series CR branch
in parallel between two floating nodes, which are not referenced to the ground and whose
circulating-current row is not zero, where the check accepts the generated chains; and the RC
form of Horrocks and Nightingale's pair ([HorrocksNightingale1976], p. 84, Fig. 3), where
Brune's condition fails at `s = 1`.

## Main definitions

* `Cslib.Electrical.Text.Decomposition.readCoeff`,
  `Cslib.Electrical.Text.Decomposition.residualCoeff`,
  `Cslib.Electrical.Text.Decomposition.residualRow`.
* `Cslib.Electrical.Text.Decomposition.checkPaired`,
  `Cslib.Electrical.Text.Decomposition.pairedCert`.
* `Cslib.Electrical.Text.Decomposition.checkChainTail`,
  `Text.Decomposition.checkChain`, `Text.Decomposition.checkPhasorPaired`,
  `Text.Decomposition.phasorPairedCert`.

## Main results

* `Cslib.Electrical.Text.Decomposition.paired_of_checkPaired`: soundness of the direct pairing
  check.
* `Cslib.Electrical.Text.Decomposition.phasorPaired_of_checkPhasorPaired`: soundness of the
  dynamic check, at every complex frequency.
-/

public section

open Finset Matrix Mathlib.Tactic.Matrix Cslib.LinearAlgebra

namespace Cslib.Electrical.Text.Decomposition

variable {N : ParsedNetlist} {D : Decomposition} {n : ℕ} {m : Fin D.parts.length → ℕ}

/-- The coefficient of the current of local branch `l` in the current that the port `p` is read
to carry: the terminal current at its positive terminal, or minus the terminal current at its
negative terminal when the positive one is the ground. -/
@[expose] def readCoeff (c : Netlist) (p : Port) (l : ℕ) : ℚ :=
  if p.pos ≠ 0 then (c.branch l).incidence p.pos else -(c.branch l).incidence p.neg

/-- The coefficient of the current of local branch `l` in the **circulating current** at local
node `x`: the terminal current at `x` minus the current that the ports, carrying the currents
read by `readCoeff`, inject at `x`. -/
@[expose] def residualCoeff (c : Netlist) {m : ℕ} (ports : Fin m → Port) (x l : ℕ) : ℚ :=
  (c.branch l).incidence x -
    (List.ofFn fun j : Fin m => (ports j).incidence x * readCoeff c (ports j) l).sum

/-- The row, over the unknowns of the joined netlist `N` with its ports `G` driven, of the
circulating current of part `P` at its local node `x`: the part's branch currents are read at the
global positions of its branch map. -/
@[expose] def residualRow (N : Netlist) {n : ℕ} (G : Fin n → Port) (P : DecompositionPart)
    {m : ℕ} (ports : Fin m → Port) (x : ℕ) : List ℚ :=
  List.ofFn fun col : Fin (N.withPorts G).size =>
    if (N.withPorts G).nodes ≤ col ∧ (col : ℕ) - (N.withPorts G).nodes < N.branches.length then
      (List.ofFn fun l : Fin P.netlist.branches.length =>
        if P.branchMap.getD l 0 = (col : ℕ) - (N.withPorts G).nodes then
          residualCoeff P.netlist ports x l else 0).sum
    else 0

variable (N D) in
/-- **The direct check of Brune's condition**, with zero input. For every part `r` and every local
node `k + 1`, the certificate gives multipliers `w` (one per equation of the joined netlist with
its ports driven, `F z + b = 0`) with `wᵀ F` equal to the row of the circulating current and
`wᵀ b = 0`. Then the circulating current is `wᵀ F z = -wᵀ b = 0` at every operating point. -/
@[expose] def checkPaired {n : ℕ} {m : Fin D.parts.length → ℕ} (ports : ∀ r, Fin (m r) → Port)
    (G : Fin n → Port) (W : List (List (List ℚ))) : Bool :=
  (List.finRange D.parts.length).all fun r => (List.finRange (D.part r).netlist.nodes).all fun k =>
    let c' := N.netlist.withPorts G
    let w := (W.getD r []).getD k []
    isZeroRows 1 c'.size (rowsMap₂ (· - ·) 1 c'.size (rowsMul 1 c'.size c'.size [w] c'.fRows)
        [residualRow N.netlist G (D.parts.get r) (ports r) ((k : ℕ) + 1)]) &&
      sumIsZero 1 (rowsMulVec 1 c'.size [w] c'.bList) []

variable (N D) in
/-- **The generator** (untrusted) of the multipliers for `checkPaired`: for each part and local
node, a solution of `Fᵀ w = row` by Gaussian elimination (`Cslib.LinearAlgebra.ratSolve`). -/
@[expose] def pairedCert {n : ℕ} {m : Fin D.parts.length → ℕ} (ports : ∀ r, Fin (m r) → Port)
    (G : Fin n → Port) : List (List (List ℚ)) :=
  let c' := N.netlist.withPorts G
  let Ft : RatTable := ⟨c'.size, c'.size, ListMatrix.transpose c'.size c'.fRows⟩
  (List.finRange D.parts.length).map fun r => (List.finRange (D.part r).netlist.nodes).map fun k =>
    ((ratSolve ⟨Ft, residualRow N.netlist G (D.parts.get r) (ports r) ((k : ℕ) + 1)⟩).solution
      ).getD []

private theorem getD_ofFn {k : ℕ} (e : Fin k → ℚ) (j : Fin k) : (List.ofFn e).getD j 0 = e j := by
  simp [List.getD_eq_getElem?_getD]

/-- The circulating current of a part at a local node, in terms of its terminal currents (real or
phasor). -/
private theorem sum_residualCoeff (c : Netlist) {m : ℕ} (ports : Fin m → Port) (x : ℕ)
    {K : Type*} [Field K] [CharZero K] (i : Fin c.branches.length → K) :
    ∑ l : Fin c.branches.length, (residualCoeff c ports x l : K) * i l =
      c.terminalCurrent i x - Port.injection ports (fun j =>
        if (ports j).pos ≠ 0 then c.terminalCurrent i (ports j).pos
        else -c.terminalCurrent i (ports j).neg) x := by
  simp only [residualCoeff, readCoeff, List.sum_ofFn, Rat.cast_sub, Rat.cast_sum, Rat.cast_mul,
    sub_mul, Finset.sum_sub_distrib, Netlist.terminalCurrent, Port.injection, Netlist.branch_eq,
    Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp only [Rat.cast_neg, Finset.mul_sum, ← Finset.sum_neg_distrib] <;>
    exact Finset.sum_congr rfl fun l _ => by ring

/-- The row of the circulating current, applied to the unknowns (real or phasor) of the joined
netlist with its ports driven, is the circulating current of the restricted part currents. -/
private theorem sum_residualRow {G : Fin n → Port} (r : Fin D.parts.length)
    {ports : Fin (m r) → Port} (x : ℕ) {K : Type*} [Field K] [CharZero K]
    {φ : Fin (N.netlist.withPorts G).nodes → K}
    {i' : Fin (N.netlist.withPorts G).branches.length → K} :
    ∑ col : Fin (N.netlist.withPorts G).size,
        (((residualRow N.netlist G (D.parts.get r) ports x).getD col 0 : ℚ) : K) *
          Fin.append φ i' col =
      ∑ l : Fin (D.part r).netlist.branches.length,
        (residualCoeff (D.part r).netlist ports x l : K) *
        D.restrictCur (fun _ => Netlist.innerCurrents G i') r 0 l := by
  classical
  have hent : ∀ col : Fin (N.netlist.withPorts G).size,
      (((residualRow N.netlist G (D.parts.get r) ports x).getD col 0 : ℚ) : K) =
        ∑ l : Fin (D.part r).netlist.branches.length,
          if (N.netlist.withPorts G).nodes ≤ col ∧
              (col : ℕ) - (N.netlist.withPorts G).nodes < N.netlist.branches.length ∧
              (D.parts.get r).branchMap.getD l 0 = (col : ℕ) - (N.netlist.withPorts G).nodes
          then (residualCoeff (D.part r).netlist ports x l : K) else 0 := by
    intro col
    simp only [residualRow, getD_ofFn]
    split_ifs with hc
    · rw [List.sum_ofFn, Rat.cast_sum]
      exact Finset.sum_congr rfl fun l _ => by
        simp only [hc.1, hc.2, true_and, apply_ite (Rat.cast (K := K)), Rat.cast_zero]
        rfl
    · rw [Rat.cast_zero]
      exact (Finset.sum_eq_zero fun l _ => ite_eq_right fun h' => hc ⟨h'.1, h'.2.1⟩).symm
  simp only [hent, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [restrictCur, ite_mul, zero_mul]
  split_ifs with hb
  · rw [Finset.sum_eq_single_of_mem
      ⟨(N.netlist.withPorts G).nodes + (D.parts.get r).branchMap.getD l 0,
        by
          have hlen := Netlist.length_withPorts (c := N.netlist) G
          simp only [Netlist.size]
          omega⟩
      (mem_univ _) fun col _ hne =>
        ite_eq_right fun ⟨h1, _, h3⟩ => hne (Fin.ext (by simp only; omega))]
    rw [ite_eq_left ⟨by simp, by simpa using hb, by simp⟩]
    congr 1
    have h0 : (D.parts.get r).branchMap.getD l 0 < (N.netlist.withPorts G).branches.length := by
      have := Netlist.length_withPorts (c := N.netlist) G
      omega
    exact Fin.append_right φ i' ⟨_, h0⟩
  · rw [mul_zero]
    exact Finset.sum_eq_zero fun col _ => ite_eq_right fun ⟨_, h2, h3⟩ => hb (h3 ▸ h2)

/-- The DC form of `sum_residualRow`, through the real matrix of the row. -/
private theorem residualRow_mulVec {G : Fin n → Port} (r : Fin D.parts.length)
    {ports : Fin (m r) → Port} (x : ℕ) {φ : Fin (N.netlist.withPorts G).nodes → ℝ}
    {i' : Fin (N.netlist.withPorts G).branches.length → ℝ} :
    (realOfRows 1 (N.netlist.withPorts G).size [residualRow N.netlist G (D.parts.get r) ports x]
        *ᵥ Fin.append φ i') 0 =
      ∑ l : Fin (D.part r).netlist.branches.length,
        (residualCoeff (D.part r).netlist ports x l : ℝ) *
        D.restrictCur (fun _ => Netlist.innerCurrents G i') r 0 l := by
  rw [← sum_residualRow (φ := φ)]
  simp only [realOfRows, Matrix.map_apply, ofLists_apply, ofList_apply, Fin.val_zero,
    List.getD_cons_zero, mulVec, dotProduct]

/-- **Soundness of the direct check.** If `checkPaired` accepts a certificate, the wiring keeps
the parts' port currents paired at every DC operating point with zero input. -/
theorem paired_of_checkPaired (hN : N.netlist.check = true)
    {G : Fin n → Port} (hG : ∀ j, (G j).check N.netlist = true) {ports : ∀ r, Fin (m r) → Port}
    {W : List (List (List ℚ))} (hW : checkPaired N D ports G W = true) :
    Paired N D ports G 0 := by
  intro φ i I hop r
  set tc := fun x => (D.part r).netlist.terminalCurrent (D.restrictCur (fun _ => i) r 0) x
  refine ⟨fun j => if (ports r j).pos ≠ 0 then tc (ports r j).pos else -tc (ports r j).neg,
    fun k => ?_⟩
  obtain ⟨i', hi', hI'⟩ := Netlist.exists_withPorts_currents (c := N.netlist) G i I
  have hop' := (Netlist.isOperatingPoint_withPorts_iff hN hG).2 ⟨hi' ▸ hop, hI'⟩
  have hc' := Netlist.withPorts_check hN hG
  replace hop' := (Netlist.isOperatingPoint_iff hc').1 hop'
  erw [mulVec_zero, add_zero] at hop'
  simp only [checkPaired, List.all_eq_true, List.mem_finRange, true_implies, Bool.and_eq_true]
    at hW
  obtain ⟨h1, h2⟩ := hW r k
  have h1' := realOfRows_eq_zero h1
  rw [← realOfRows_sub, ← realOfRows_mul] at h1'
  have h2' : realOfRows 1 (N.netlist.withPorts G).size [((W.getD r []).getD k [])] *ᵥ
      realOfList _ (N.netlist.withPorts G).bList = 0 :=
    realOfRows_mulVec_eq_zero_of_sumIsZero h2
  have key := congrArg (fun M => (M *ᵥ Fin.append (Fin.append φ I) i') 0) (sub_eq_zero.1 h1')
  beta_reduce at key
  erw [← mulVec_mulVec] at key
  erw [eq_neg_of_add_eq_zero_left hop', mulVec_neg, h2', neg_zero, residualRow_mulVec,
    hi'] at key
  have := sum_residualCoeff (D.part r).netlist (ports r) ((k : ℕ) + 1)
    (D.restrictCur (fun _ => i) r 0)
  rw [← key] at this
  simp only [Pi.zero_apply] at this
  linarith

/-! ### The dynamic certificate: Brune's condition at every frequency -/

/-- The conditions of a multiplier chain `w₀, …, w_d` after its head: `w_k F = w_{k-1} E` for
`1 ≤ k ≤ d`, and `w_d E = 0`, on the columns `j < n`. -/
@[expose] def checkChainTail (n : ℕ) (E F : ℕ → ℕ → ℚ) : List (List ℚ) → Bool
  | [] => true
  | [w] => (List.range n).all fun j => decide (rowComb n E w j = 0)
  | w :: w' :: ws => (List.range n).all (fun j => decide (rowComb n F w' j = rowComb n E w j)) &&
      checkChainTail n E F (w' :: ws)

/-- **A multiplier chain for a row `c`** of the pencil `s E - F`: a nonempty list `w₀, …, w_d` with
`-w₀ F = c`, `w_k F = w_{k-1} E` for `1 ≤ k ≤ d`, and `w_d E = 0`. Then the polynomial multiplier
`w (s) = Σ_k s^k w_k` satisfies `w (s) (s E - F) = c` at every `s`. -/
@[expose] def checkChain (n : ℕ) (E F : ℕ → ℕ → ℚ) (c : List ℚ) : List (List ℚ) → Bool
  | [] => false
  | w :: ws => (List.range n).all (fun j => decide (rowComb n F w j + c.getD j 0 = 0)) &&
      checkChainTail n E F (w :: ws)

variable (N D) in
/-- **The dynamic check of Brune's condition.** For every part `r` and every local node `k + 1`,
the certificate gives a multiplier chain (`checkChain`) for the row of the circulating current
over the pencil `s E - F` of the joined netlist with its ports driven. Then the circulating
current vanishes at every phasor solution, at every complex frequency
(`phasorPaired_of_checkPhasorPaired`). -/
@[expose] def checkPhasorPaired (ports : ∀ r, Fin (m r) → Port) (G : Fin n → Port)
    (W : List (List (List (List ℚ)))) : Bool :=
  (List.finRange D.parts.length).all fun r => (List.finRange (D.part r).netlist.nodes).all fun k =>
    let c' := N.netlist.withPorts G
    checkChain c'.size c'.eEntry c'.fEntry
      (residualRow N.netlist G (D.parts.get r) (ports r) ((k : ℕ) + 1)) ((W.getD r []).getD k [])

variable (N D) in
/-- **The generator** (untrusted) of the chains for `checkPhasorPaired`, of length `d + 1`: for
each part and local node, a solution `w₀, …, w_d` of the linear conditions of `checkChain`
(unknown `n k + r` is entry `r` of `w_k`, equation `n e + j` is column `j` of condition `e`), by
Gaussian elimination (`Cslib.LinearAlgebra.ratSolve`). -/
@[expose] def phasorPairedCert {n : ℕ} {m : Fin D.parts.length → ℕ}
    (ports : ∀ r, Fin (m r) → Port) (G : Fin n → Port) (d : ℕ) : List (List (List (List ℚ))) :=
  let c' := N.netlist.withPorts G
  let sz := c'.size
  let A : RatTable := ⟨(d + 2) * sz, (d + 1) * sz, (List.range ((d + 2) * sz)).map fun eq =>
    (List.range ((d + 1) * sz)).map fun col =>
      (if col / sz = eq / sz then c'.fEntry (col % sz) (eq % sz) else 0) -
        (if col / sz + 1 = eq / sz then c'.eEntry (col % sz) (eq % sz) else 0)⟩
  (List.finRange D.parts.length).map fun r => (List.finRange (D.part r).netlist.nodes).map fun k =>
    let row := residualRow N.netlist G (D.parts.get r) (ports r) ((k : ℕ) + 1)
    let w := ((ratSolve ⟨A, (List.range ((d + 2) * sz)).map fun eq =>
      if eq < sz then -row.getD eq 0 else 0⟩).solution).getD []
    (List.range (d + 1)).map fun e => (w.drop (e * sz)).take sz

/-- At a phasor solution with zero input, every row of the pencil `s E - F` vanishes: the rows
are those of `Netlist.pencilAt` (`Netlist.pencilAt_mulVec_castAdd`,
`Netlist.pencilAt_mulVec_natAdd`). -/
private theorem sum_pencil_row_eq_zero {c : Netlist} {s : ℂ} {φ : Fin c.nodes → ℂ}
    {i : Fin c.branches.length → ℂ} (h : c.IsPhasor s 0 φ i) (r : Fin c.size) :
    ∑ j : Fin c.size, (s * (c.eEntry r j : ℂ) - (c.fEntry r j : ℂ)) * Fin.append φ i j = 0 := by
  rw [show ∑ j : Fin c.size, (s * (c.eEntry r j : ℂ) - (c.fEntry r j : ℂ)) * Fin.append φ i j =
      (c.pencilAt s *ᵥ Fin.append φ i) r by simp only [mulVec, dotProduct, Netlist.pencilAt_apply]]
  refine Fin.addCases (fun k => ?_) (fun b => ?_) r
  · rw [Netlist.pencilAt_mulVec_castAdd]
    exact h.kcl k
  · rw [Netlist.pencilAt_mulVec_natAdd]
    have hl := h.law b
    cases he : (c.branches.get b).elem <;> rw [he] at hl <;>
      simp only [Element.PhasorLaw, inputValue_zero] at hl <;>
      simp only [Element.stamp, Rat.cast_zero, Rat.cast_one, Rat.cast_neg] <;>
      first | linear_combination hl | linear_combination -hl

private theorem sum_rowComb_mul {c : Netlist} {s : ℂ} {z : Fin c.size → ℂ}
    (hz : ∀ r : Fin c.size,
      ∑ j : Fin c.size, (s * (c.eEntry r j : ℂ) - (c.fEntry r j : ℂ)) * z j = 0)
    (w : List ℚ) :
    s * ∑ j : Fin c.size, (rowComb c.size c.eEntry w j : ℂ) * z j =
      ∑ j : Fin c.size, (rowComb c.size c.fEntry w j : ℂ) * z j := by
  rw [← sub_eq_zero, Finset.mul_sum, ← Finset.sum_sub_distrib]
  simp only [rowComb_eq_sum, Rat.cast_sum, Rat.cast_mul, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun r _ => ?_
  have := congrArg (fun t => (w.getD r 0 : ℂ) * t) (hz r)
  simp only [mul_zero, Finset.mul_sum] at this
  rw [← this]
  exact Finset.sum_congr rfl fun j _ => by ring

private theorem checkChainTail_sound {c : Netlist} {s : ℂ} {z : Fin c.size → ℂ}
    (hz : ∀ r : Fin c.size,
      ∑ j : Fin c.size, (s * (c.eEntry r j : ℂ) - (c.fEntry r j : ℂ)) * z j = 0) :
    ∀ (w : List ℚ) (ws : List (List ℚ)), checkChainTail c.size c.eEntry c.fEntry (w :: ws) = true →
      ∑ j : Fin c.size, (rowComb c.size c.eEntry w j : ℂ) * z j = 0
  | w, [], h => by
    simp only [checkChainTail, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
    exact Finset.sum_eq_zero fun j _ => by rw [h j j.isLt]; simp
  | w, w' :: ws, h => by
    simp only [checkChainTail, Bool.and_eq_true, List.all_eq_true, List.mem_range,
      decide_eq_true_eq] at h
    have ih := checkChainTail_sound hz w' ws h.2
    calc ∑ j : Fin c.size, (rowComb c.size c.eEntry w j : ℂ) * z j
        = ∑ j : Fin c.size, (rowComb c.size c.fEntry w' j : ℂ) * z j :=
          Finset.sum_congr rfl fun j _ => by rw [h.1 j j.isLt]
      _ = 0 := by rw [← sum_rowComb_mul hz, ih, mul_zero]

/-- **Soundness of a multiplier chain**: if `checkChain` accepts a chain for the row `c`, then
`c z = 0` for every `z` in the kernel of `s E - F`, at every `s`. -/
private theorem checkChain_sound {c : Netlist} {s : ℂ} {z : Fin c.size → ℂ}
    (hz : ∀ r : Fin c.size,
      ∑ j : Fin c.size, (s * (c.eEntry r j : ℂ) - (c.fEntry r j : ℂ)) * z j = 0)
    {row : List ℚ} {ws : List (List ℚ)} (h : checkChain c.size c.eEntry c.fEntry row ws = true) :
    ∑ j : Fin c.size, ((row.getD j 0 : ℚ) : ℂ) * z j = 0 := by
  obtain _ | ⟨w, ws⟩ := ws
  · simp [checkChain] at h
  simp only [checkChain, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at h
  have key : ∑ j : Fin c.size, (rowComb c.size c.fEntry w j : ℂ) * z j = 0 := by
    rw [← sum_rowComb_mul hz, checkChainTail_sound hz w ws h.2, mul_zero]
  rw [← neg_eq_zero, ← key, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [eq_neg_of_add_eq_zero_left (h.1 j j.isLt)]
  push_cast
  ring

/-- **Soundness of the dynamic check.** If `checkPhasorPaired` accepts a certificate, the wiring
keeps the parts' port currents paired at every complex frequency `s`. -/
theorem phasorPaired_of_checkPhasorPaired (hN : N.netlist.check = true)
    {G : Fin n → Port} (hG : ∀ j, (G j).check N.netlist = true) {ports : ∀ r, Fin (m r) → Port}
    {W : List (List (List (List ℚ)))} (hW : checkPhasorPaired N D ports G W = true) (s : ℂ) :
    PhasorPaired N D ports G s := by
  intro Φ i I hop r
  set tc := fun x => (D.part r).netlist.terminalCurrent (D.restrictCur (fun _ => i) r 0) x
  refine ⟨fun j => if (ports r j).pos ≠ 0 then tc (ports r j).pos else -tc (ports r j).neg,
    fun k => ?_⟩
  obtain ⟨i', hi', hI'⟩ := Netlist.exists_withPorts_currents (c := N.netlist) G i I
  have hop' := (Netlist.isPhasor_withPorts_iff hN hG).2 ⟨hi' ▸ hop, hI'⟩
  simp only [checkPhasorPaired, List.all_eq_true, List.mem_finRange, true_implies] at hW
  have key := checkChain_sound (sum_pencil_row_eq_zero hop') (hW r k)
  rw [sum_residualRow (φ := Fin.append Φ I), hi'] at key
  have := sum_residualCoeff (D.part r).netlist (ports r) ((k : ℕ) + 1)
    (D.restrictCur (fun _ => i) r 0)
  rw [key] at this
  exact sub_eq_zero.1 this.symm

/-! ### Clients -/

/-- A sum over the branches of a netlist written out, as a sum over `Fin k`. -/
private theorem sum_len {l : List Branch} {k : ℕ} (h : l.length = k) (f : Fin l.length → ℂ) :
    ∑ b, f b = ∑ b : Fin k, f (Fin.cast h.symm b) := by
  subst h
  rfl

/-- An RC section: `1 Ω` from node 1 to node 2 and `1 F` from node 2 to the ground. -/
private def rcSection : Netlist :=
  { nodes := 2, inputs := 0, branches := [⟨1, 2, .resistor 1⟩, ⟨2, 0, .capacitor 1⟩] }

/-- Two RC sections in cascade, joined at node 2. -/
private def rcCascade : ParsedNetlist :=
  ⟨{ nodes := 3, inputs := 0, branches := rcSection.branches ++
    [⟨2, 3, .resistor 1⟩, ⟨3, 0, .capacitor 1⟩] }, [], [], []⟩

/-- `rcCascade` split into its two sections, with the ports `(1, 0)` and `(2, 0)` each. -/
private def rcCascadeDec : Decomposition where
  parts := [⟨⟨rcSection, [1, 2], [1, 2], []⟩, [0, 1]⟩, ⟨⟨rcSection, [1, 2], [2, 3], []⟩, [2, 3]⟩]
  probes := []

private theorem rcCascadeDec_check : rcCascadeDec.check rcCascade = true := by decide +kernel

/-- **The RC–RC cascade at every complex frequency**: the phasor port behaviour of the joined
netlist is the cascade of the sections' (`phasorPortBehavior_iff_cascade`). -/
private example (s : ℂ) (V I : Fin 2 → ℂ) :
    rcCascade.netlist.PhasorPortBehavior ![⟨1, 0⟩, ⟨3, 0⟩] s V I ↔
      TwoPort.cascade (rcSection.PhasorPortBehavior ![⟨1, 0⟩, ⟨2, 0⟩] s)
        (rcSection.PhasorPortBehavior ![⟨1, 0⟩, ⟨2, 0⟩] s) V I :=
  phasorPortBehavior_iff_cascade (D := rcCascadeDec) rcCascadeDec_check (p := ⟨0, by decide⟩)
    (q := ⟨1, by decide⟩) (by decide) (ports := fun _ => ![⟨1, 0⟩, ⟨2, 0⟩])
    (by decide +kernel) (x₁ := 1) (x₂ := 2) (x₃ := 3) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by funext j; fin_cases j <;> rfl)
    (by funext j; fin_cases j <;> rfl) s V I

/-- **The dynamic check accepts the RC–RC cascade**, with the generated chains (of length one:
the circulating-current rows of ground-referenced parts are zero), so the port currents stay
paired at every complex frequency. -/
private example (s : ℂ) : PhasorPaired (m := fun _ => 2) rcCascade rcCascadeDec
    (fun _ => ![⟨1, 0⟩, ⟨2, 0⟩]) ![⟨1, 0⟩, ⟨3, 0⟩] s :=
  phasorPaired_of_checkPhasorPaired (by decide +kernel) (by decide) (W :=
    phasorPairedCert rcCascade rcCascadeDec (fun _ => ![⟨1, 0⟩, ⟨2, 0⟩]) ![⟨1, 0⟩, ⟨3, 0⟩] 0)
    (by decide +kernel) s

/-- A series RC branch between terminals 1 and 2, through the internal node 3. -/
private def rcSeries : Netlist :=
  { nodes := 3, inputs := 0, branches := [⟨1, 3, .resistor 1⟩, ⟨3, 2, .capacitor 1⟩] }

/-- A series CR branch between terminals 1 and 2, through the internal node 3. -/
private def crSeries : Netlist :=
  { nodes := 3, inputs := 0, branches := [⟨1, 3, .capacitor 1⟩, ⟨3, 2, .resistor 1⟩] }

/-- `rcSeries` and `crSeries` in parallel between nodes 1 and 2 (their internal nodes are 3 and
4), with no connection to the ground. -/
private def rcBridge : ParsedNetlist :=
  ⟨{ nodes := 4, inputs := 0, branches := rcSeries.branches ++
    [⟨1, 4, .capacitor 1⟩, ⟨4, 2, .resistor 1⟩] }, [], [], []⟩

/-- `rcBridge` split into its two branches, each with the floating port `(1, 2)`. -/
private def rcBridgeDec : Decomposition where
  parts := [⟨⟨rcSeries, [1, 2], [1, 2, 3], []⟩, [0, 1]⟩,
    ⟨⟨crSeries, [1, 2], [1, 2, 4], []⟩, [2, 3]⟩]
  probes := []

/-- The parts of `rcBridge` are not referenced to the ground, so
`phasorPaired_of_groundReferenced` does not apply. -/
private example : ¬ GroundReferenced (rcBridgeDec.part ⟨0, by decide⟩) ![⟨1, 2⟩] := by decide

/-- The circulating current of `rcSeries` at its terminal 2 is not zero as a row: it is the
current of the resistor minus that of the capacitor, which vanishes on the solutions only by
Kirchhoff's current law at the internal node. -/
private example :
    (residualRow rcBridge.netlist ![⟨1, 2⟩] (rcBridgeDec.parts.get ⟨0, by decide⟩) ![⟨1, 2⟩]
      2).any (· ≠ 0) = true := by
  decide +kernel

/-- **The dynamic check accepts a wiring that is not referenced to the ground**, with the
generated chains (the row is not zero, so neither are the chains): the port currents of the
two branches of `rcBridge` stay paired at every complex frequency. -/
private example (s : ℂ) : PhasorPaired (m := fun _ => 1) rcBridge rcBridgeDec
    (fun _ => ![⟨1, 2⟩]) ![⟨1, 2⟩] s :=
  phasorPaired_of_checkPhasorPaired (by decide +kernel) (by decide) (W :=
    phasorPairedCert rcBridge rcBridgeDec (fun _ => ![⟨1, 2⟩]) ![⟨1, 2⟩] 0)
    (by decide +kernel) s

/-- Horrocks and Nightingale's network `N_I` ([HorrocksNightingale1976], p. 84, Fig. 3,
terminal 4 as the ground) with its conductance between terminals 1 and 2 replaced by a
`1 F` capacitor: `1 Ω` from 3 to the ground and a current `v₂` from 1 to the ground. -/
private def hnRC : Netlist :=
  { nodes := 3, inputs := 0,
    branches := [⟨1, 2, .capacitor 1⟩, ⟨3, 0, .resistor 1⟩, ⟨1, 0, .vccs 1 2 0⟩] }

/-- `N_II` with the same replacement. -/
private def hnRC' : Netlist :=
  { nodes := 3, inputs := 0, branches := [⟨1, 2, .capacitor 1⟩, ⟨3, 0, .resistor 1⟩] }

/-- `hnRC` and `hnRC'` in parallel, terminal to terminal, with the ports `(1, 3)` and `(2, 0)`. -/
private def hnRCPair : ParsedNetlist :=
  ⟨{ nodes := 3, inputs := 0, branches := hnRC.branches ++ hnRC'.branches }, [], [], []⟩

private def hnRCDec : Decomposition where
  parts := [⟨⟨hnRC, [1, 2, 3], [1, 2, 3], []⟩, [0, 1, 2]⟩,
    ⟨⟨hnRC', [1, 2, 3], [1, 2, 3], []⟩, [3, 4]⟩]
  probes := []

/-- **Brune's condition fails for the RC form of Horrocks and Nightingale's pair** at `s = 1`: at
the phasor port solution with port voltages `(0, 2)` and port currents `(-1, 3)`, the currents
entering `hnRC` at terminals 1 and 3 do not cancel. -/
private example : ¬ PhasorPaired (m := fun _ => 2) hnRCPair hnRCDec (fun _ => ![⟨1, 3⟩, ⟨2, 0⟩])
    ![⟨1, 3⟩, ⟨2, 0⟩] 1 := by
  intro hp
  have hsol : hnRCPair.netlist.IsPhasorPortSolution ![⟨1, 3⟩, ⟨2, 0⟩] 1 ![1 / 2, 2, 1 / 2]
      ![-3 / 2, 1 / 2, 2, -3 / 2, 1 / 2] ![-1, 3] := by
    refine ⟨fun b => ?_, fun k => ?_⟩
    · fin_cases b <;>
        simp [hnRCPair, hnRC, hnRC', Element.PhasorLaw, Netlist.branchVoltage, potential] <;>
        norm_num
    · simp only [Netlist.terminalCurrent]
      rw [sum_len (k := 5) rfl]
      fin_cases k <;>
        simp [hnRCPair, hnRC, hnRC', Fin.sum_univ_five, Branch.incidence, Port.injection,
          Port.incidence] <;> norm_num
  obtain ⟨J, hJ⟩ := hp _ _ _ hsol ⟨0, by decide⟩
  have h1 := hJ ⟨0, by decide⟩
  have h3 := hJ ⟨2, by decide⟩
  simp only [Netlist.terminalCurrent] at h1 h3
  rw [sum_len (k := 3) rfl] at h1 h3
  simp only [Branch.incidence, hnRCDec, hnRC, hnRC', List.length_cons, List.length_nil,
    Nat.reduceAdd, Fin.zero_eta, Fin.isValue, part, List.get_eq_getElem, Fin.coe_ofNat_eq_mod,
    Nat.zero_mod, List.getElem_cons_zero, Fin.cast_eq_self, zero_add, Rat.cast_sub, restrictCur,
    List.getD_eq_getElem?_getD, Fin.is_lt, getElem?_pos, Option.getD_some, hnRCPair,
    List.cons_append, List.nil_append, List.append_eq, one_div, mul_dite, mul_zero,
    Fin.sum_univ_three, Nat.ofNat_pos, ↓reduceDIte, ↓reduceIte, Rat.cast_one, OfNat.ofNat_ne_one,
    Rat.cast_zero, sub_zero, Matrix.cons_val_zero, one_mul, Nat.one_mod, List.getElem_cons_succ,
    Nat.one_lt_ofNat, zero_ne_one, sub_self, Fin.mk_one, Matrix.cons_val_one, zero_mul, add_zero,
    Nat.mod_succ, Nat.reduceLT, Fin.reduceFinMk, Matrix.cons_val, Port.injection, Port.incidence,
    Fin.sum_univ_two, Matrix.cons_val_fin_one, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
    OfNat.zero_ne_ofNat, zero_sub, neg_mul] at h1 h3
  have := congrArg₂ (· + ·) h1 h3
  norm_num at this

end Cslib.Electrical.Text.Decomposition
