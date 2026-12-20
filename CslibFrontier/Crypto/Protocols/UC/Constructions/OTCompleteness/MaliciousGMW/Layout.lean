/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.MPC.CircuitEval
public import CslibFrontier.Crypto.Protocols.UC.Functionality.AuthGMW

/-!
# Wire Layout, Topological Circuit Spec, and Expected Wire Values for `fAuthGMW`-Hybrid GMW

Defines the wire-ID allocation (`gmwInputWire`, `gmwZeroBarrier`, `gmwOutBase`, `gmwOutWire`,
`gmwCapVal`, `gmwCap`), strictly increasing topological wire specification (`gmwWireSpec`,
`gmwSpecOp`, `gmwPartyOpenWires`), expected logical Boolean values (`gmwExpectedVal`), and the
wire dependency closure invariant `WireDeps` for `maliciousGMWAuthProtocol`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.gmwInputWire`, `Cslib.Crypto.Protocols.UC.gmwZeroBarrier`,
  `Cslib.Crypto.Protocols.UC.gmwOutBase`, `Cslib.Crypto.Protocols.UC.gmwOutWire`,
  `Cslib.Crypto.Protocols.UC.gmwCapVal`, `Cslib.Crypto.Protocols.UC.gmwCap`: wire-ID layout.
* `Cslib.Crypto.Protocols.UC.gmwWireSpec`, `Cslib.Crypto.Protocols.UC.gmwSpecOp`,
  `Cslib.Crypto.Protocols.UC.gmwPartyOpenWires`: topological wire and opening specifications.
* `Cslib.Crypto.Protocols.UC.gmwExpectedVal`, `Cslib.Crypto.Protocols.UC.WireDeps`: expected
  logical wire values and dependency closure invariant.

## Main results

* `Cslib.Crypto.Protocols.UC.gmwWireSpec_sorted`,
  `Cslib.Crypto.Protocols.UC.gmwSpecOp_eq_some_iff`,
  `Cslib.Crypto.Protocols.UC.mem_gmwWireSpec_input_iff`,
  `Cslib.Crypto.Protocols.UC.gmwWireSpec_mem_lt_cap`,
  `Cslib.Crypto.Protocols.UC.gmwWireSpec_inBounds`,
  `Cslib.Crypto.Protocols.UC.gmwWireSpec_deps_mem`: topological and bounds laws for `gmwWireSpec`.
* `Cslib.Crypto.Protocols.UC.evalWireOp_eq_gmwExpectedVal`,
  `Cslib.Crypto.Protocols.UC.WireDeps.allInputs_of_openWire`: evaluation agreement and barrier
  input-completeness under `WireDeps`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits

/-! ### Wire layout and topological circuit specification -/

/-- Wire ID carrying party `owner`'s `k`-th input bit. -/
def gmwInputWire (n wIn : ℕ) (owner : Fin n) (k : Fin wIn) : ℕ :=
  (finProdFinEquiv (owner, k)).val

@[local grind =] private def gmwBarrier (n wIn t : ℕ) : ℕ := n * wIn + t

/-- Wire ID of the constant-`false` input-completeness barrier wire. -/
def gmwZeroBarrier (n wIn : ℕ) : ℕ := 2 * (n * wIn) + 1

@[local grind =] private def gmwGateBase (n wIn : ℕ) : ℕ := 2 * (n * wIn) + 2

@[local grind =] private def gmwGateAux1 (n wIn k : ℕ) : ℕ := gmwGateBase n wIn + 3 * k

@[local grind =] private def gmwGateAux2 (n wIn k : ℕ) : ℕ := gmwGateBase n wIn + 3 * k + 1

@[local grind =] private def gmwGateOut (n wIn k : ℕ) : ℕ := gmwGateBase n wIn + 3 * k + 2

private def gmwWireId (n wIn g : ℕ) : Wire (n * wIn) g → ℕ
  | .input u => u.val
  | .gate k => gmwGateOut n wIn k.val

/-- Starting wire ID for masked circuit output wires. -/
def gmwOutBase (n wIn : ℕ) {mOut : ℕ}
    (C : Circuit Boolean.signature (n * wIn) mOut) : ℕ :=
  gmwGateBase n wIn + 3 * C.size

/-- Masked output wire ID for party `r`'s `j`-th output bit. -/
def gmwOutWire (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (r : Fin n) (j : Fin wOut) : ℕ :=
  gmwOutBase n wIn C + (finProdFinEquiv (r, j)).val

/-- Constant wire-ID upper bound for `maliciousGMWAuthProtocol`. -/
def gmwCapVal (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) : ℕ :=
  gmwOutBase n wIn C + n * wOut

/-- Wire-ID capacity function passed to `fAuthGMW` (constant in `κ`). -/
@[expose] def gmwCap (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) : ℕ → ℕ :=
  fun _ => gmwCapVal n wIn wOut C

attribute [local grind =] gmwZeroBarrier gmwOutBase gmwOutWire gmwCapVal

/-- `gmwCapVal` equals `gmwOutBase n wIn C + n * wOut`. -/
theorem gmwCapVal_eq (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    gmwCapVal n wIn wOut C = gmwOutBase n wIn C + n * wOut := by rfl

/-- `gmwCapVal` is strictly positive for every circuit. -/
theorem gmwCapVal_pos (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    0 < gmwCapVal n wIn wOut C := by grind

/-- `gmwInputWire` evaluates to `(finProdFinEquiv (owner, k)).val`. -/
theorem gmwInputWire_eq (n wIn : ℕ) (owner : Fin n) (k : Fin wIn) :
    gmwInputWire n wIn owner k = (finProdFinEquiv (owner, k)).val := by rfl

/-- `gmwOutWire` lies in `[gmwOutBase, gmwCapVal)`. -/
theorem gmwOutWire_bounds (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (r : Fin n) (j : Fin wOut) :
    gmwOutBase n wIn C ≤ gmwOutWire n wIn wOut C r j ∧
      gmwOutWire n wIn wOut C r j < gmwCapVal n wIn wOut C := by
  have := (finProdFinEquiv (r, j)).isLt
  grind

/-- Subtracting `gmwOutBase` from `gmwOutWire` recovers `finProdFinEquiv (r, j)`. -/
theorem gmwOutWire_sub_outBase (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (r : Fin n) (j : Fin wOut) :
    gmwOutWire n wIn wOut C r j - gmwOutBase n wIn C = (finProdFinEquiv (r, j)).val := by grind

private def gmwLinePairs (n wIn size : ℕ) (k : Fin size)
    (line : Line Boolean.signature (n * wIn) size) : List (ℕ × AuthGMWWireOp n) :=
  match line with
  | ⟨.const b, _⟩ => [(gmwGateOut n wIn k.val, .gate (.const b))]
  | ⟨.not, ws⟩ => [(gmwGateOut n wIn k.val, .gate (.not (gmwWireId n wIn size (ws 0))))]
  | ⟨.and, ws⟩ =>
    [(gmwGateOut n wIn k.val,
      .gate (.and (gmwWireId n wIn size (ws 0)) (gmwWireId n wIn size (ws 1))))]
  | ⟨.or, ws⟩ =>
    let u₁ := gmwWireId n wIn size (ws 0)
    let u₂ := gmwWireId n wIn size (ws 1)
    [(gmwGateAux1 n wIn k.val, .gate (.xor u₁ u₂)),
     (gmwGateAux2 n wIn k.val, .gate (.and u₁ u₂)),
     (gmwGateOut n wIn k.val, .gate (.xor (gmwGateAux1 n wIn k.val) (gmwGateAux2 n wIn k.val)))]

private abbrev gmwInSpec (n wIn : ℕ) : List (ℕ × AuthGMWWireOp n) :=
  (List.finRange (n * wIn)).map fun u => (u.val, AuthGMWWireOp.input (finProdFinEquiv.symm u).1)

private abbrev gmwBarSpec (n wIn : ℕ) : List (ℕ × AuthGMWWireOp n) :=
  (gmwBarrier n wIn 0, AuthGMWWireOp.gate (.const false)) ::
    (List.finRange (n * wIn)).map (fun t =>
      (gmwBarrier n wIn (t.val + 1), .gate (.xor (gmwBarrier n wIn t.val) t.val))) ++
    [(gmwZeroBarrier n wIn, .gate (.xor (gmwBarrier n wIn (n * wIn)) (gmwBarrier n wIn (n * wIn))))]

private abbrev gmwGateSpec (n wIn : ℕ) {mOut : ℕ}
    (C : Circuit Boolean.signature (n * wIn) mOut) : List (ℕ × AuthGMWWireOp n) :=
  (List.finRange C.size).flatMap fun k => gmwLinePairs n wIn C.size k (C.program.lines k)

private abbrev gmwOutSpec (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) : List (ℕ × AuthGMWWireOp n) :=
  (List.finRange (n * wOut)).map fun u =>
    (gmwOutBase n wIn C + u.val,
      AuthGMWWireOp.gate (.xor (gmwWireId n wIn C.size (C.outputs u)) (gmwZeroBarrier n wIn)))

/-- Strictly increasing topological list of all `(wireId, wireOp)` definitions for circuit `C`. -/
def gmwWireSpec (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) : List (ℕ × AuthGMWWireOp n) :=
  gmwInSpec n wIn ++ gmwBarSpec n wIn ++ gmwGateSpec n wIn C ++ gmwOutSpec n wIn wOut C

/-- Canonical wire operation prescribed by `gmwWireSpec` at wire `w`. -/
def gmwSpecOp (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (w : ℕ) : Option (AuthGMWWireOp n) :=
  ((gmwWireSpec n wIn wOut C).find? fun p => p.1 == w).map Prod.snd

/-- List of wires opened to party `i`: `gmwZeroBarrier` followed by party `i`'s `wOut` outputs. -/
def gmwPartyOpenWires (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (i : Fin n) : List ℕ :=
  gmwZeroBarrier n wIn :: (List.finRange wOut).map (gmwOutWire n wIn wOut C i)

/-- `gmwSpecOp` looks up wire `w` in `gmwWireSpec` and projects its operation. -/
theorem gmwSpecOp_eq (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (w : ℕ) :
    gmwSpecOp n wIn wOut C w = ((gmwWireSpec n wIn wOut C).find? (·.1 == w)).map Prod.snd := by rfl

/-- `gmwPartyOpenWires` consists of `gmwZeroBarrier` followed by party `r`'s output wires. -/
theorem gmwPartyOpenWires_eq (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (r : Fin n) :
    gmwPartyOpenWires n wIn wOut C r =
      gmwZeroBarrier n wIn :: (List.finRange wOut).map (gmwOutWire n wIn wOut C r) := by rfl

/-- Membership characterization for `gmwPartyOpenWires`. -/
theorem mem_gmwPartyOpenWires_iff {n wIn wOut : ℕ}
    {C : Circuit Boolean.signature (n * wIn) (n * wOut)} {r : Fin n} {w : ℕ} :
    w ∈ gmwPartyOpenWires n wIn wOut C r ↔
      w = gmwZeroBarrier n wIn ∨ ∃ j : Fin wOut, w = gmwOutWire n wIn wOut C r j := by
  simp [gmwPartyOpenWires, eq_comm]

/-- Every wire in `gmwPartyOpenWires` lies strictly below `gmwCapVal`. -/
theorem gmwPartyOpenWires_lt_cap {n wIn wOut : ℕ}
    {C : Circuit Boolean.signature (n * wIn) (n * wOut)} {r : Fin n} {w : ℕ}
    (hw : w ∈ gmwPartyOpenWires n wIn wOut C r) : w < gmwCapVal n wIn wOut C := by
  rcases mem_gmwPartyOpenWires_iff.mp hw with rfl | ⟨j, rfl⟩
  · grind
  · exact (gmwOutWire_bounds n wIn wOut C r j).2

private theorem gmwWireId_lt_gateOut {n wIn size : ℕ} (k : Fin size)
    (p : Program Boolean.signature (n * wIn) size)
    (s : Fin (Boolean.signature.Arity (p.lines k).op)) :
    gmwWireId n wIn size ((p.lines k).wires s) < gmwGateAux1 n wIn k.val := by
  cases hw : (p.lines k).wires s with
  | input u => grind [gmwWireId, u.isLt]
  | gate j => grind [gmwWireId, p.lt_of_lines_wires_eq_gate k s j hw]

private theorem gmwWireId_lt_outBase {n wIn wOut : ℕ}
    {C : Circuit Boolean.signature (n * wIn) (n * wOut)} (u : Wire (n * wIn) C.size) :
    gmwWireId n wIn C.size u < gmwOutBase n wIn C := by
  cases u with
  | input i => grind [gmwWireId, i.isLt]
  | gate k => grind [gmwWireId, k.isLt]

private theorem gmwLinePairs_sorted_bounds {n wIn size : ℕ} (k : Fin size)
    (line : Line Boolean.signature (n * wIn) size) :
    ((gmwLinePairs n wIn size k line).map Prod.fst).Pairwise (· < ·) ∧
    ∀ p ∈ gmwLinePairs n wIn size k line,
      gmwGateAux1 n wIn k.val ≤ p.1 ∧ p.1 ≤ gmwGateOut n wIn k.val := by
  rcases line with ⟨op, ws⟩
  cases op <;> simp only [gmwLinePairs, List.map_cons, List.map_nil, List.pairwise_cons,
    List.Pairwise.nil, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    and_true] <;> grind

private theorem pairwise_lt_append_of_bound {L₁ L₂ : List ℕ} {B : ℕ}
    (h₁ : L₁.Pairwise (· < ·)) (h₂ : L₂.Pairwise (· < ·))
    (hl : ∀ x ∈ L₁, x < B) (hr : ∀ x ∈ L₂, B ≤ x) : (L₁ ++ L₂).Pairwise (· < ·) :=
  List.pairwise_append.mpr ⟨h₁, h₂, fun a ha b hb => Nat.lt_of_lt_of_le (hl a ha) (hr b hb)⟩

private theorem gmwWireSpec_part_bounds {n wIn wOut : ℕ}
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    (∀ x ∈ (gmwInSpec n wIn).map Prod.fst, x < n * wIn) ∧
    (∀ x ∈ (gmwBarSpec n wIn).map Prod.fst, n * wIn ≤ x ∧ x < gmwGateBase n wIn) ∧
    (∀ x ∈ (gmwGateSpec n wIn C).map Prod.fst, gmwGateBase n wIn ≤ x ∧ x < gmwOutBase n wIn C) ∧
    (∀ x ∈ (gmwOutSpec n wIn wOut C).map Prod.fst, gmwOutBase n wIn C ≤ x) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [gmwInSpec, List.mem_map, List.mem_finRange, true_and]
    rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
    exact u.isLt
  · simp only [gmwBarSpec, List.mem_map, List.mem_append, List.mem_cons, List.mem_finRange,
      true_and, List.not_mem_nil, or_false]
    rintro _ ⟨_, (rfl | ⟨t, rfl⟩) | rfl, rfl⟩ <;> grind
  · simp only [gmwGateSpec, List.mem_map, List.mem_flatMap, List.mem_finRange, true_and]
    rintro _ ⟨p, ⟨k, hp⟩, rfl⟩
    grind [(gmwLinePairs_sorted_bounds k (C.program.lines k)).2 p hp, k.isLt]
  · simp only [gmwOutSpec, List.mem_map, List.mem_finRange, true_and]
    rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
    omega

/-- `gmwWireSpec` lists wire IDs in strictly increasing order. -/
theorem gmwWireSpec_sorted (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    ((gmwWireSpec n wIn wOut C).map Prod.fst).Pairwise (· < ·) := by
  obtain ⟨hin, hbar, hgate, hout⟩ := gmwWireSpec_part_bounds C
  have h2 : ((gmwBarSpec n wIn).map Prod.fst).Pairwise (· < ·) := by
    simp only [gmwBarSpec, List.map_append, List.map_cons, List.map_nil, List.map_map,
      Function.comp_def]
    refine pairwise_lt_append_of_bound (B := gmwZeroBarrier n wIn) ?_ (by simp) (fun x hx => ?_)
      (by simp)
    · refine List.pairwise_cons.mpr ⟨fun x hx => ?_, List.pairwise_map.mpr
        ((List.pairwise_lt_finRange (n * wIn)).imp fun _ => by grind)⟩
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx
      grind
    simp only [List.mem_cons, List.mem_map, List.mem_finRange, true_and] at hx
    rcases hx with rfl | ⟨t, rfl⟩ <;> grind
  have h3 : ((gmwGateSpec n wIn C).map Prod.fst).Pairwise (· < ·) := by
    rw [gmwGateSpec, List.map_flatMap, List.pairwise_flatMap]
    refine ⟨fun k _ => (gmwLinePairs_sorted_bounds k (C.program.lines k)).1,
      (List.pairwise_lt_finRange C.size).imp fun {a b} hab x hx y hy => ?_⟩
    obtain ⟨pa, hpa, rfl⟩ := List.mem_map.mp hx
    obtain ⟨pb, hpb, rfl⟩ := List.mem_map.mp hy
    grind [(gmwLinePairs_sorted_bounds a (C.program.lines a)).2 pa hpa,
      (gmwLinePairs_sorted_bounds b (C.program.lines b)).2 pb hpb]
  rw [gmwWireSpec, List.map_append, List.map_append, List.map_append]
  refine pairwise_lt_append_of_bound (B := gmwOutBase n wIn C)
    (pairwise_lt_append_of_bound (B := gmwGateBase n wIn)
      (pairwise_lt_append_of_bound (B := n * wIn)
        (by simpa [gmwInSpec, List.map_map, List.pairwise_map] using
          List.pairwise_lt_finRange (n * wIn))
        h2 hin fun x hx => (hbar x hx).1)
      h3 (fun x hx => by rcases List.mem_append.mp hx with hx | hx <;> grind)
      fun x hx => (hgate x hx).1)
    (by
      rw [gmwOutSpec, List.map_map, List.pairwise_map]
      exact (List.pairwise_lt_finRange (n * wOut)).imp fun h => by
        dsimp only [Function.comp_def]
        omega)
    (fun x hx => by
      rcases List.mem_append.mp hx with hx | hx
      · rcases List.mem_append.mp hx with hx | hx <;> grind
      · exact (hgate x hx).2)
    hout

private theorem fst_of_find?_eq_some {α : Type} {L : List (ℕ × α)} {w : ℕ} {p : ℕ × α}
    (h : L.find? (·.1 == w) = some p) : p.1 = w :=
  beq_iff_eq.mp (List.find?_some (p := fun q : ℕ × α => q.1 == w) h)

/-- `gmwSpecOp` matches membership in `gmwWireSpec`. -/
theorem gmwSpecOp_eq_some_iff {n wIn wOut : ℕ}
    {C : Circuit Boolean.signature (n * wIn) (n * wOut)} {w : ℕ} {op : AuthGMWWireOp n} :
    gmwSpecOp n wIn wOut C w = some op ↔ (w, op) ∈ gmwWireSpec n wIn wOut C := by
  unfold gmwSpecOp
  constructor
  · intro h
    obtain ⟨⟨w', op'⟩, hfind, rfl⟩ := Option.map_eq_some_iff.mp h
    have heq : w' = w := fst_of_find?_eq_some hfind
    exact heq ▸ List.mem_of_find?_eq_some hfind
  · intro hmem
    have hnodup : ((gmwWireSpec n wIn wOut C).map Prod.fst).Nodup :=
      (gmwWireSpec_sorted n wIn wOut C).imp Nat.ne_of_lt
    obtain ⟨p, hfind⟩ : ∃ p, (gmwWireSpec n wIn wOut C).find? (·.1 == w) = some p := by
      cases hf : (gmwWireSpec n wIn wOut C).find? (·.1 == w) with
      | some p => exact ⟨p, rfl⟩
      | none => exact absurd (List.find?_eq_none.mp hf (w, op) hmem) (by simp)
    rw [List.nodup_map_iff_inj_on (List.Nodup.of_map Prod.fst hnodup)] at hnodup
    rw [hfind, hnodup p (List.mem_of_find?_eq_some hfind) (w, op) hmem (fst_of_find?_eq_some hfind)]
    rfl

private theorem gmwWireSpec_unique {n wIn wOut : ℕ}
    {C : Circuit Boolean.signature (n * wIn) (n * wOut)} {w : ℕ} {op₁ op₂ : AuthGMWWireOp n}
    (h₁ : (w, op₁) ∈ gmwWireSpec n wIn wOut C) (h₂ : (w, op₂) ∈ gmwWireSpec n wIn wOut C) :
    op₁ = op₂ :=
  Option.some.inj ((gmwSpecOp_eq_some_iff.mpr h₁).symm.trans (gmwSpecOp_eq_some_iff.mpr h₂))

/-- An input-wire entry `(w, .input owner)` appears in `gmwWireSpec` iff `w < n * wIn` and `owner`
is the first component of `finProdFinEquiv.symm ⟨w, hw⟩`. -/
theorem mem_gmwWireSpec_input_iff {n wIn wOut : ℕ}
    {C : Circuit Boolean.signature (n * wIn) (n * wOut)} {w : ℕ} {owner : Fin n} :
    (w, AuthGMWWireOp.input owner) ∈ gmwWireSpec n wIn wOut C ↔
      ∃ h : w < n * wIn, (finProdFinEquiv.symm ⟨w, h⟩).1 = owner := by
  constructor
  · intro hmem
    simp only [gmwWireSpec, List.mem_append, List.mem_map, List.mem_finRange, true_and,
      List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap] at hmem
    rcases hmem with ((⟨u, h⟩ | ((h | ⟨_, h⟩) | h)) | ⟨k, hk⟩) | ⟨_, h⟩
    · obtain ⟨rfl, hop⟩ := Prod.mk.inj h
      exact ⟨u.isLt, AuthGMWWireOp.input.inj hop⟩
    · cases (Prod.mk.inj h).2
    · cases (Prod.mk.inj h).2
    · cases (Prod.mk.inj h).2
    · rcases hline : C.program.lines k with ⟨op', ws⟩
      rw [hline] at hk
      cases op' <;> simp [gmwLinePairs] at hk
    · cases (Prod.mk.inj h).2
  · rintro ⟨hw, rfl⟩
    simp only [gmwWireSpec, List.mem_append, List.mem_map, List.mem_finRange, true_and]
    exact Or.inl (Or.inl (Or.inl ⟨⟨w, hw⟩, rfl⟩))

private theorem gmwLinePairs_deps_lt {n wIn size : ℕ} (k : Fin size)
    (P : Program Boolean.signature (n * wIn) size) {p : ℕ × AuthGMWWireOp n}
    (hp : p ∈ gmwLinePairs n wIn size k (P.lines k)) :
    ∀ u ∈ p.2.deps, u < p.1 := by
  have h0 := gmwWireId_lt_gateOut k P
  generalize P.lines k = line at hp h0
  rcases line with ⟨op, ws⟩
  intro u hu
  cases op <;> simp only [gmwLinePairs, List.mem_cons, List.not_mem_nil, or_false] at hp <;>
    rcases hp with rfl | rfl | rfl <;>
    simp only [AuthGMWWireOp.deps, List.mem_cons, List.not_mem_nil, or_false] at hu <;>
    grind [h0 0, h0 1]

/-- Every entry in `gmwWireSpec` lies below `gmwCapVal` and depends only on strictly earlier
wires. -/
theorem gmwWireSpec_mem_lt_cap {n wIn wOut : ℕ}
    {C : Circuit Boolean.signature (n * wIn) (n * wOut)}
    {p : ℕ × AuthGMWWireOp n} (hp : p ∈ gmwWireSpec n wIn wOut C) :
    p.1 < gmwCapVal n wIn wOut C ∧ ∀ u ∈ p.2.deps, u < p.1 := by
  simp only [gmwWireSpec, List.mem_append, List.mem_map, List.mem_finRange, true_and,
    List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap] at hp
  rcases hp with ((⟨u, rfl⟩ | ((rfl | ⟨t, rfl⟩) | rfl)) | ⟨k, hk⟩) | ⟨u, rfl⟩
  · exact ⟨by grind [u.isLt], fun _ h => nomatch h⟩
  · exact ⟨by grind, fun _ h => nomatch h⟩
  · exact ⟨by grind [t.isLt], fun u hu => by
      simp only [AuthGMWWireOp.deps, List.mem_cons, List.not_mem_nil, or_false] at hu
      grind [t.isLt]⟩
  · exact ⟨by grind, fun u hu => by
      simp only [AuthGMWWireOp.deps, List.mem_cons, List.not_mem_nil, or_false] at hu
      grind⟩
  · exact ⟨by grind [(gmwLinePairs_sorted_bounds k (C.program.lines k)).2 p hk, k.isLt],
      gmwLinePairs_deps_lt k C.program hk⟩
  · exact ⟨by grind [u.isLt], fun w hw => by
      simp only [AuthGMWWireOp.deps, List.mem_cons, List.not_mem_nil, or_false] at hw
      grind [gmwWireId_lt_outBase (C := C) (C.outputs u)]⟩

/-- Every entry in `gmwWireSpec` has in-bounds wire ID and operand wire IDs below `gmwCapVal`. -/
theorem gmwWireSpec_inBounds {n wIn wOut : ℕ}
    {C : Circuit Boolean.signature (n * wIn) (n * wOut)}
    {p : ℕ × AuthGMWWireOp n} (hp : p ∈ gmwWireSpec n wIn wOut C) :
    p.1 < gmwCapVal n wIn wOut C ∧ p.2.inBounds (gmwCapVal n wIn wOut C) = true := by
  obtain ⟨h1, h2⟩ := gmwWireSpec_mem_lt_cap hp
  exact ⟨h1, (AuthGMWWireOp.inBounds_iff_deps _ _).mpr fun u hu => (h2 u hu).trans h1⟩

private theorem mem_gmwWireSpec_of_linePairs {n wIn wOut : ℕ}
    {C : Circuit Boolean.signature (n * wIn) (n * wOut)} (k : Fin C.size)
    {q : ℕ × AuthGMWWireOp n} (hq : q ∈ gmwLinePairs n wIn C.size k (C.program.lines k)) :
    q ∈ gmwWireSpec n wIn wOut C := by
  simp only [gmwWireSpec, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and]
  exact Or.inl (Or.inr ⟨k, hq⟩)

private theorem mem_gmwWireSpec_wireId {n wIn wOut : ℕ}
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (w : Wire (n * wIn) C.size) :
    ∃ op, (gmwWireId n wIn C.size w, op) ∈ gmwWireSpec n wIn wOut C := by
  cases w with
  | input u => exact ⟨_, mem_gmwWireSpec_input_iff.mpr ⟨u.isLt, rfl⟩⟩
  | gate k =>
    rcases hline : C.program.lines k with ⟨op, ws⟩
    have ⟨op', h'⟩ : ∃ op', (gmwWireId n wIn C.size (.gate k), op') ∈
        gmwLinePairs n wIn C.size k (C.program.lines k) := by
      rw [hline]
      cases op <;> simp [gmwLinePairs, gmwWireId, exists_or]
    exact ⟨op', mem_gmwWireSpec_of_linePairs k h'⟩

private theorem mem_gmwWireSpec_barrier_succ {n wIn wOut : ℕ}
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) {t : ℕ} (ht : t < n * wIn) :
    (gmwBarrier n wIn (t + 1), AuthGMWWireOp.gate (.xor (gmwBarrier n wIn t) t)) ∈
      gmwWireSpec n wIn wOut C := by
  simp only [gmwWireSpec, List.mem_append, List.mem_cons, List.mem_map, List.mem_finRange, true_and]
  exact Or.inl (Or.inl (Or.inr (Or.inl (Or.inr ⟨⟨t, ht⟩, rfl⟩))))

private theorem mem_gmwWireSpec_barrier {n wIn wOut : ℕ}
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (t : ℕ) (ht : t ≤ n * wIn) :
    ∃ op, (gmwBarrier n wIn t, op) ∈ gmwWireSpec n wIn wOut C := by
  cases t with
  | zero => exact ⟨.gate (.const false), by simp [gmwWireSpec]⟩
  | succ t => exact ⟨_, mem_gmwWireSpec_barrier_succ C ht⟩

private theorem mem_gmwWireSpec_zeroBarrier_exact (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    (gmwZeroBarrier n wIn,
      AuthGMWWireOp.gate (.xor (gmwBarrier n wIn (n * wIn)) (gmwBarrier n wIn (n * wIn)))) ∈
      gmwWireSpec n wIn wOut C := by
  simp [gmwWireSpec]

/-- `gmwZeroBarrier` is specified in `gmwWireSpec`. -/
theorem mem_gmwWireSpec_zeroBarrier (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    ∃ op, (gmwZeroBarrier n wIn, op) ∈ gmwWireSpec n wIn wOut C :=
  ⟨_, mem_gmwWireSpec_zeroBarrier_exact n wIn wOut C⟩

private theorem mem_gmwWireSpec_outWire_exact (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (r : Fin n) (j : Fin wOut) :
    (gmwOutWire n wIn wOut C r j,
      AuthGMWWireOp.gate (.xor (gmwWireId n wIn C.size (C.outputs (finProdFinEquiv (r, j))))
        (gmwZeroBarrier n wIn))) ∈ gmwWireSpec n wIn wOut C := by
  simp only [gmwWireSpec, gmwOutWire, List.mem_append, List.mem_map, List.mem_finRange, true_and]
  exact Or.inr ⟨finProdFinEquiv (r, j), rfl⟩

/-- Every masked output wire `gmwOutWire` is specified in `gmwWireSpec`. -/
theorem mem_gmwWireSpec_outWire (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (r : Fin n) (j : Fin wOut) :
    ∃ op, (gmwOutWire n wIn wOut C r j, op) ∈ gmwWireSpec n wIn wOut C :=
  ⟨_, mem_gmwWireSpec_outWire_exact n wIn wOut C r j⟩

/-- Every dependency wire of an entry in `gmwWireSpec` also appears in `gmwWireSpec`. -/
theorem gmwWireSpec_deps_mem {n wIn wOut : ℕ}
    {C : Circuit Boolean.signature (n * wIn) (n * wOut)}
    {p : ℕ × AuthGMWWireOp n} (hp : p ∈ gmwWireSpec n wIn wOut C)
    {u : ℕ} (hu : u ∈ p.2.deps) :
    ∃ op', (u, op') ∈ gmwWireSpec n wIn wOut C := by
  simp only [gmwWireSpec, List.mem_append, List.mem_map, List.mem_finRange, true_and,
    List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap] at hp
  rcases hp with ((⟨_, rfl⟩ | ((rfl | ⟨t, rfl⟩) | rfl)) | ⟨k, hk⟩) | ⟨v, rfl⟩
  · cases hu
  · cases hu
  · rcases (by simpa [AuthGMWWireOp.deps] using hu : u = gmwBarrier n wIn t.val ∨ u = t.val) with
      rfl | rfl
    · exact mem_gmwWireSpec_barrier C t.val (Nat.le_of_lt t.isLt)
    · exact mem_gmwWireSpec_wireId C (.input t)
  · rcases (by simpa [AuthGMWWireOp.deps] using hu : u = gmwBarrier n wIn (n * wIn)) with rfl
    exact mem_gmwWireSpec_barrier C (n * wIn) (le_refl _)
  · rcases hline : C.program.lines k with ⟨op, ws⟩
    rw [hline] at hk
    cases op <;> simp only [gmwLinePairs, List.mem_cons, List.not_mem_nil, or_false] at hk <;>
      rcases hk with rfl | rfl | rfl <;>
      simp only [AuthGMWWireOp.deps, List.mem_cons, List.not_mem_nil, or_false] at hu
    · exact hu ▸ mem_gmwWireSpec_wireId C (ws 0)
    · rcases hu with rfl | rfl <;> exact mem_gmwWireSpec_wireId C _
    · rcases hu with rfl | rfl <;> exact mem_gmwWireSpec_wireId C _
    · rcases hu with rfl | rfl <;> exact mem_gmwWireSpec_wireId C _
    · have ⟨op', h'⟩ : ∃ op', (u, op') ∈ gmwLinePairs n wIn C.size k (C.program.lines k) := by
        rcases hu with rfl | rfl <;> simp [hline, gmwLinePairs, exists_or]
      exact ⟨op', mem_gmwWireSpec_of_linePairs k h'⟩
  · rcases (by simpa [AuthGMWWireOp.deps] using hu :
        u = gmwWireId n wIn C.size (C.outputs v) ∨ u = gmwZeroBarrier n wIn) with rfl | rfl
    · exact mem_gmwWireSpec_wireId C (C.outputs v)
    · exact mem_gmwWireSpec_zeroBarrier n wIn wOut C

/-! ### Expected logical wire values -/

private def gmwBarrierVal {n wIn : ℕ} (x : Fin n → BitString wIn) : ℕ → Bool
  | 0 => false
  | t + 1 =>
    let prev := gmwBarrierVal x t
    if h : t < n * wIn then prev ^^ BitString.blocksEquiv.symm x ⟨t, h⟩ else prev

/-- Expected logical Boolean value of wire `w` under input vector `x`. -/
def gmwExpectedVal (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut))
    (x : Fin n → BitString wIn) (w : ℕ) : Bool :=
  let flat := BitString.blocksEquiv.symm x
  let tr := C.program.trace Boolean.interpretation flat
  if h0 : w < n * wIn then
    flat ⟨w, h0⟩
  else if h1 : w < gmwZeroBarrier n wIn then
    gmwBarrierVal x (w - n * wIn)
  else if h2 : w = gmwZeroBarrier n wIn then
    false
  else if h3 : w < gmwOutBase n wIn C then
    let k : Fin C.size := ⟨(w - gmwGateBase n wIn) / 3, by grind⟩
    let rem := (w - gmwGateBase n wIn) % 3
    if rem = 2 then
      tr (.gate k)
    else
      match C.program.lines k with
      | ⟨.or, ws⟩ =>
        if rem = 0 then tr (ws 0) ^^ tr (ws 1) else tr (ws 0) && tr (ws 1)
      | _ => false
  else if h4 : w < gmwCapVal n wIn wOut C then
    tr (C.outputs ⟨w - gmwOutBase n wIn C, by grind⟩)
  else
    false

@[local simp]
private theorem gmwExpectedVal_input {n wIn wOut : ℕ}
    {C : Circuit Boolean.signature (n * wIn) (n * wOut)}
    {x : Fin n → BitString wIn} (u : Fin (n * wIn)) :
    gmwExpectedVal n wIn wOut C x u.val = BitString.blocksEquiv.symm x u := by
  simp [gmwExpectedVal, u.isLt]

private theorem gmwExpectedVal_barrier {n wIn wOut : ℕ}
    {C : Circuit Boolean.signature (n * wIn) (n * wOut)}
    {x : Fin n → BitString wIn} {t : ℕ} (ht : t ≤ n * wIn) :
    gmwExpectedVal n wIn wOut C x (gmwBarrier n wIn t) = gmwBarrierVal x t := by
  unfold gmwExpectedVal
  split_ifs <;> grind

/-- `gmwZeroBarrier` always evaluates to `false`. -/
theorem gmwExpectedVal_zeroBarrier (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (x : Fin n → BitString wIn) :
    gmwExpectedVal n wIn wOut C x (gmwZeroBarrier n wIn) = false := by
  unfold gmwExpectedVal
  split_ifs <;> grind

@[local simp]
private theorem gmwExpectedVal_gateOut {n wIn wOut : ℕ}
    {C : Circuit Boolean.signature (n * wIn) (n * wOut)}
    {x : Fin n → BitString wIn} (k : Fin C.size) :
    gmwExpectedVal n wIn wOut C x (gmwGateOut n wIn k.val) =
      C.program.trace Boolean.interpretation (BitString.blocksEquiv.symm x) (.gate k) := by
  unfold gmwExpectedVal
  split_ifs <;> grind [k.isLt]

@[local simp]
private theorem gmwExpectedVal_wireId {n wIn wOut : ℕ}
    {C : Circuit Boolean.signature (n * wIn) (n * wOut)}
    {x : Fin n → BitString wIn} (u : Wire (n * wIn) C.size) :
    gmwExpectedVal n wIn wOut C x (gmwWireId n wIn C.size u) =
      C.program.trace Boolean.interpretation (BitString.blocksEquiv.symm x) u := by
  cases u <;> simp [gmwWireId]

private theorem gmwExpectedVal_aux {n wIn wOut : ℕ}
    {C : Circuit Boolean.signature (n * wIn) (n * wOut)}
    {x : Fin n → BitString wIn} (k : Fin C.size)
    {ws : Fin 2 → Wire (n * wIn) C.size} (hl : C.program.lines k = ⟨.or, ws⟩) :
    let tr := C.program.trace Boolean.interpretation (BitString.blocksEquiv.symm x)
    gmwExpectedVal n wIn wOut C x (gmwGateAux1 n wIn k.val) = (tr (ws 0) ^^ tr (ws 1)) ∧
    gmwExpectedVal n wIn wOut C x (gmwGateAux2 n wIn k.val) = (tr (ws 0) && tr (ws 1)) := by
  constructor <;>
    (unfold gmwExpectedVal
     split_ifs <;> grind [k.isLt])

/-- Each masked output wire `gmwOutWire` evaluates to `MPC.circuitFunctionality`. -/
theorem gmwExpectedVal_outWire (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut))
    (x : Fin n → BitString wIn) (r : Fin n) (j : Fin wOut) :
    gmwExpectedVal n wIn wOut C x (gmwOutWire n wIn wOut C r j) =
      MPC.circuitFunctionality n wIn wOut C x r j := by
  unfold gmwExpectedVal
  have h4 := (gmwOutWire_bounds n wIn wOut C r j).2
  split_ifs <;> try grind
  have hsub : (⟨gmwOutWire n wIn wOut C r j - gmwOutBase n wIn C, by grind⟩ : Fin (n * wOut)) =
      finProdFinEquiv (r, j) := Fin.ext (gmwOutWire_sub_outBase n wIn wOut C r j)
  rw [hsub]
  rfl

private theorem evalWireOp_bin_eq {n wIn wOut : ℕ}
    {C : Circuit Boolean.signature (n * wIn) (n * wOut)} {a : AuthGMWState n}
    {x : Fin n → BitString wIn}
    (hw : ∀ w b, a.wires w = some b → b = gmwExpectedVal n wIn wOut C x w)
    {u₁ u₂ : ℕ} {f : Bool → Bool → Bool} {v : Bool}
    (h : (match a.wires u₁, a.wires u₂ with
      | some b₁, some b₂ => some (f b₁ b₂) | _, _ => none) = some v) :
    v = f (gmwExpectedVal n wIn wOut C x u₁) (gmwExpectedVal n wIn wOut C x u₂) := by
  cases h1 : a.wires u₁ <;> cases h2 : a.wires u₂ <;> simp only [h1, h2, Option.some.injEq] at h
  all_goals first | contradiction | rw [← h, hw _ _ h1, hw _ _ h2]

private theorem evalWireOp_linePair {n wIn wOut : ℕ}
    {C : Circuit Boolean.signature (n * wIn) (n * wOut)} {a : AuthGMWState n}
    {x : Fin n → BitString wIn}
    (hw : ∀ w b, a.wires w = some b → b = gmwExpectedVal n wIn wOut C x w)
    {k : Fin C.size} {w : ℕ} {op : AuthGMWWireOp n} {v : Bool}
    (hk : (w, op) ∈ gmwLinePairs n wIn C.size k (C.program.lines k))
    (heval : a.evalWireOp w op = some v) :
    v = gmwExpectedVal n wIn wOut C x w := by
  have hor : ∀ p q : Bool, ((p ^^ q) ^^ (p && q)) = (p || q) := by decide
  rcases hline : C.program.lines k with ⟨op', ws⟩
  rw [hline] at hk
  have htr := hline ▸ C.program.trace_gate Boolean.interpretation (BitString.blocksEquiv.symm x) k
  cases op' <;> simp only [gmwLinePairs, List.mem_cons, List.not_mem_nil, or_false] at hk
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hk
    simp only [AuthGMWState.evalWireOp, Option.some.injEq] at heval
    simpa [htr, Boolean.interpretation] using heval.symm
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hk
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp heval
    simp [hw _ _ hb, htr, Boolean.interpretation]
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hk
    simp [evalWireOp_bin_eq hw heval, htr, Boolean.interpretation]
  · obtain ⟨ha1, ha2⟩ := gmwExpectedVal_aux (x := x) k hline
    rcases hk with h | h | h <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    · simp [evalWireOp_bin_eq hw heval, ha1]
    · simp [evalWireOp_bin_eq hw heval, ha2]
    · simp [evalWireOp_bin_eq hw heval, ha1, ha2, hor, htr, Boolean.interpretation]

/-- Evaluating any wire operation prescribed by `gmwWireSpec` against consistent wire and input
values produces `gmwExpectedVal`. -/
theorem evalWireOp_eq_gmwExpectedVal {n wIn wOut : ℕ}
    {C : Circuit Boolean.signature (n * wIn) (n * wOut)} {a : AuthGMWState n}
    {x : Fin n → BitString wIn}
    (hin : ∀ i k b, a.inputVal (gmwInputWire n wIn i k) i = some b → x i k = b)
    (hw : ∀ w b, a.wires w = some b → b = gmwExpectedVal n wIn wOut C x w)
    {w : ℕ} {op : AuthGMWWireOp n} {v : Bool}
    (hspec : (w, op) ∈ gmwWireSpec n wIn wOut C) (heval : a.evalWireOp w op = some v) :
    v = gmwExpectedVal n wIn wOut C x w := by
  simp only [gmwWireSpec, List.mem_append, List.mem_map, List.mem_finRange, true_and,
    List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap] at hspec
  rcases hspec with ((⟨u, h⟩ | ((h | ⟨t, h⟩) | h)) | ⟨k, hk⟩) | ⟨u, h⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hidx : gmwInputWire n wIn (finProdFinEquiv.symm u).1 (finProdFinEquiv.symm u).2 = u.val :=
      by simp only [gmwInputWire, Prod.mk.eta, Equiv.apply_symm_apply]
    rw [gmwExpectedVal_input, BitString.blocksEquiv_symm_apply, hin _ _ v (hidx.symm ▸ heval)]
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h.symm
    simp only [AuthGMWState.evalWireOp, Option.some.injEq] at heval
    simpa [gmwExpectedVal_barrier (Nat.zero_le _), gmwBarrierVal] using heval.symm
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    rw [evalWireOp_bin_eq hw heval, gmwExpectedVal_barrier (Nat.le_of_lt t.isLt),
      gmwExpectedVal_input, gmwExpectedVal_barrier t.isLt]
    simp [gmwBarrierVal, t.isLt]
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h.symm
    simp [evalWireOp_bin_eq hw heval, gmwExpectedVal_zeroBarrier]
  · exact evalWireOp_linePair hw hk heval
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hpos : gmwOutBase n wIn C + u.val =
        gmwOutWire n wIn wOut C (finProdFinEquiv.symm u).1 (finProdFinEquiv.symm u).2 := by
      simp only [gmwOutWire, Prod.mk.eta, Equiv.apply_symm_apply]
    simp only [evalWireOp_bin_eq hw heval, gmwExpectedVal_wireId, gmwExpectedVal_zeroBarrier,
      Bool.xor_false, hpos, gmwExpectedVal_outWire, MPC.circuitFunctionality, BitString.block_apply,
      Circuit.eval, Prod.mk.eta, Equiv.apply_symm_apply]
    rfl

/-! ### Wire dependency closure invariant `WireDeps` -/

/-- Wire dependency closure invariant: every defined wire comes from `gmwWireSpec`, its operands
are defined, and defined input wires have committed `inputVal` and locked `wireCmd`. -/
structure WireDeps (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (a : AuthGMWState n) : Prop where
  /-- Every defined wire is specified in `gmwWireSpec` with defined dependencies and committed
  owner inputs. -/
  spec : ∀ w, (a.wires w).isSome = true → ∃ op, (w, op) ∈ gmwWireSpec n wIn wOut C ∧
    (∀ u ∈ op.deps, (a.wires u).isSome = true) ∧
    (∀ owner, op = .input owner →
      (a.inputVal w owner).isSome = true ∧ a.wireCmd w owner = some (.input owner))

private theorem WireDeps.barrier_le {n wIn wOut : ℕ}
    {C : Circuit Boolean.signature (n * wIn) (n * wOut)} {a : AuthGMWState n}
    (hd : WireDeps n wIn wOut C a) :
    ∀ t ≤ n * wIn, (a.wires (gmwBarrier n wIn t)).isSome = true →
      ∀ s < t, (a.wires s).isSome = true := by
  intro t ht hdef
  induction t with
  | zero => exact fun _ hs => absurd hs (Nat.not_lt_zero _)
  | succ t ih =>
    obtain ⟨op, hop, hdeps, _⟩ := hd.spec _ hdef
    obtain rfl := gmwWireSpec_unique hop (mem_gmwWireSpec_barrier_succ C ht)
    intro s hs
    rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | rfl
    · exact ih (Nat.le_of_lt ht) (hdeps _ (by simp [AuthGMWWireOp.deps])) s hlt
    · exact hdeps _ (by simp [AuthGMWWireOp.deps])

/-- Once any wire in `gmwPartyOpenWires` is defined under `WireDeps`, every party has committed
every input bit and locked its corresponding input command. -/
theorem WireDeps.allInputs_of_openWire {n wIn wOut : ℕ}
    {C : Circuit Boolean.signature (n * wIn) (n * wOut)} {a : AuthGMWState n}
    (hd : WireDeps n wIn wOut C a) {w : ℕ} {r : Fin n}
    (hopen : w ∈ gmwPartyOpenWires n wIn wOut C r) (hdef : (a.wires w).isSome = true) :
    ∀ (i : Fin n) (k : Fin wIn),
      (a.inputVal (gmwInputWire n wIn i k) i).isSome = true ∧
      a.wireCmd (gmwInputWire n wIn i k) i = some (.input i) := by
  have hzb : (a.wires (gmwZeroBarrier n wIn)).isSome = true := by
    rcases mem_gmwPartyOpenWires_iff.mp hopen with rfl | ⟨j, rfl⟩
    · exact hdef
    · obtain ⟨_, hop, hdeps, _⟩ := hd.spec _ hdef
      obtain rfl := gmwWireSpec_unique hop (mem_gmwWireSpec_outWire_exact n wIn wOut C r j)
      exact hdeps _ (by simp [AuthGMWWireOp.deps])
  obtain ⟨_, hop, hdeps, _⟩ := hd.spec _ hzb
  obtain rfl := gmwWireSpec_unique hop (mem_gmwWireSpec_zeroBarrier_exact n wIn wOut C)
  intro i k
  have hwi := hd.barrier_le (n * wIn) (le_refl _) (hdeps _ (by simp [AuthGMWWireOp.deps]))
    (gmwInputWire n wIn i k) (finProdFinEquiv (i, k)).isLt
  obtain ⟨_, hop', _, hin⟩ := hd.spec _ hwi
  exact hin i (gmwWireSpec_unique hop' (mem_gmwWireSpec_input_iff.mpr
    ⟨(finProdFinEquiv (i, k)).isLt, by simp only [gmwInputWire, Fin.eta, Equiv.symm_apply_apply]⟩))

/-! ### Scoped `grind` layout spine (`MaliciousGMW`) -/

namespace MaliciousGMW

attribute [scoped grind =] gmwSpecOp_eq_some_iff mem_gmwPartyOpenWires_iff

scoped grind_pattern gmwPartyOpenWires_lt_cap => w ∈ gmwPartyOpenWires n wIn wOut C r
scoped grind_pattern gmwWireSpec_inBounds => p ∈ gmwWireSpec n wIn wOut C

end MaliciousGMW

end Cslib.Crypto.Protocols.UC

end
