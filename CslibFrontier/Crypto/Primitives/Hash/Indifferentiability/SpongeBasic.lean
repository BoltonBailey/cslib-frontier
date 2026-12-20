/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.Hash.Indifferentiability.Basic
public import CslibFrontier.Crypto.Primitives.Hash.Sponge
public import CslibFrontier.Languages.Probabilistic.RandomPermutation

/-!
# Sponge Indifferentiability Foundations

This module sets up the core definitions and structural bridges for the indifferentiability proofs
of the sponge construction over a random transformation (`spongeRFConstruction`, `simSpongeRF`)
and a random permutation (`spongeRPConstruction`, `simSpongeRP`), after
[BertoniDaemenPeetersVanAssche2008].

Unlike Merkle–Damgård, the sponge construction does **not** require prefix-free padding: any
injective nonempty padding whose final block is nonzero (`IsSpongePadding`) suffices, including
the standard non-prefix-free `pad10*` rule (`Cslib.BitString.pad10star`).

## Scope

* **Information-theoretic / query-bounded model:** Distinguishers `D` and simulators
  (`simSpongeRF`, `simSpongeRP`) are arbitrary probabilistic oracle programs (`ProbOracleComp`)
  with no computational runtime restriction; security guarantees hold against query-bounded
  adversaries.
* **`IndiffSimulator.QueryBounded`:** `simSpongeRF_queryBounded` and `simSpongeRP_queryBounded`
  certify `(simSpongeRF k padInv).QueryBounded 1` and `(simSpongeRP k padInv).QueryBounded 1`,
  meaning at most `1` ideal `F`-query **per primitive `P`-call** (ignoring private uniform draws).
* **Citation status (unregistered helper module):** `[BertoniDaemenPeetersVanAssche2008]` is
  cited as background from bibliographic metadata in `references.bib` only; the primary PDF was not
  inspected locally, so no internal section, theorem, or page locators or `CslibFrontierResults/`
  registrations are claimed here.

## Main definitions

* `Cslib.Crypto.IsSpongePadding`, `Cslib.Crypto.spongeDecodePos`:
  sponge-compliant padding and unique `(message, squeezeIndex)` decoding.
* `Cslib.Crypto.spongePad10Star`, `Cslib.Crypto.spongeUnpad10Star`: `pad10*` padding and its exact
  computable partial decoder.
* `Cslib.Crypto.indiffEagerUniformPerm`: eagerly sampled uniform permutation `(P, P⁻¹)`.
* `Cslib.Crypto.spongeRFConstruction`, `Cslib.Crypto.spongeRPConstruction`,
  `Cslib.Crypto.spongeEval`: oracle and functional multi-block sponge constructions bridged to
  `Cslib.Crypto.Sponge.hash`.
* `Cslib.Crypto.SpongeIndiffSimState`, `Cslib.Crypto.simSpongeRF`, `Cslib.Crypto.simSpongeRP`:
  explicit capacity-tree simulators.

## Main results

* `Cslib.Crypto.isSpongePadding_pad10star`, `Cslib.Crypto.spongeUnpad10Star_eq_some_iff`,
  `Cslib.Crypto.spongeDecodePos_eq_some_iff`: padding and exact partial-decoding properties.
* `Cslib.Crypto.list_ofFn_spongeEval_pad10star_eq_hash`: bridge to `Cslib.Crypto.Sponge.hash`.
* `Cslib.Crypto.simSpongeRF_queryBounded`, `Cslib.Crypto.simSpongeRP_queryBounded`: explicit
  per-call `F`-query budget `1` for both sponge simulators.

## References

* [G. Bertoni, J. Daemen, M. Peeters, and G. Van Assche, *On the Indifferentiability of the Sponge
  Construction*][BertoniDaemenPeetersVanAssche2008].
-/

public section

namespace Cslib.Crypto

open Cslib Cslib.OracleComp Cslib.Probability Cslib.Crypto.Sponge Cslib.RandomPermutation
open scoped ENNReal

/-! ### Sponge-compliant padding and trailing-zero stripping -/

/-- Sponge-compliant padding (after [BertoniDaemenPeetersVanAssche2008]): every padded block
sequence is nonempty,
distinct messages have distinct padded block sequences, and the final block is nonzero so that
appending zero blocks during multi-block squeezing never collides with another padded message.
Notably, `pad` need **not** be prefix-free. -/
structure IsSpongePadding {M R : Type} [Zero R] (pad : M → List R) : Prop where
  /-- Every padded message has at least one block. -/
  ne_nil : ∀ m, pad m ≠ []
  /-- Distinct messages have distinct padded block sequences. -/
  injective : Function.Injective pad
  /-- The last block of every padded message is nonzero. -/
  last_ne_zero : ∀ m, (pad m).getLast (ne_nil m) ≠ 0

private theorem spongeDropZeros_reconstruct {R : Type} [Zero R] [DecidableEq R] (l : List R) :
    List.replicate (l.takeWhile (fun x => decide (x = 0))).length 0 ++
      l.dropWhile (fun x => decide (x = 0)) = l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    by_cases hx : x = 0
    · subst hx
      simp [List.replicate_succ, ih]
    · simp [hx]

private theorem spongeStripZeros_reconstruct {R : Type} [Zero R] [DecidableEq R] (blks : List R) :
    (blks.reverse.dropWhile (fun x => decide (x = 0))).reverse ++
      List.replicate (blks.reverse.takeWhile (fun x => decide (x = 0))).length 0 = blks := by
  have h := congrArg List.reverse (spongeDropZeros_reconstruct blks.reverse)
  simpa [List.reverse_append, List.reverse_replicate] using h

private theorem spongeStripZeros_append_replicate {R : Type} [Zero R] [DecidableEq R]
    (core : List R) (hne : core ≠ []) (hlast : core.getLast hne ≠ 0) (j : ℕ) :
    let blks := core ++ List.replicate j 0
    (blks.reverse.dropWhile (fun x => decide (x = 0))).reverse = core ∧
      (blks.reverse.takeWhile (fun x => decide (x = 0))).length = j := by
  have hrev_ne : core.reverse ≠ [] := by simp [hne]
  have hhead : decide (core.reverse.head hrev_ne = 0) = false := by
    rw [List.head_reverse]
    exact decide_eq_false hlast
  have hboth :
      (List.replicate j 0 ++ core.reverse).dropWhile (fun x => decide (x = 0)) = core.reverse ∧
        (List.replicate j 0 ++ core.reverse).takeWhile (fun x => decide (x = 0)) =
          List.replicate j 0 := by
    induction j with
    | zero =>
      cases hr : core.reverse with
      | nil => exact absurd hr hrev_ne
      | cons y ys =>
        have hy : decide (y = 0) = false := by simpa [hr] using hhead
        simp [hy]
    | succ j ih =>
      simp only [List.replicate_succ, List.cons_append, List.dropWhile_cons, List.takeWhile_cons,
        decide_true, ↓reduceIte, ih.1, ih.2, and_self]
  simp only [List.reverse_append, List.reverse_replicate, hboth.1, hboth.2, List.reverse_reverse,
    List.length_replicate, and_self]

/-- Decode a block path `blks` into a `(message, squeezeIndex)` pair when `blks` equals
`pad m ++ List.replicate j.val 0` for `j : Fin (k + 1)`. -/
@[expose] def spongeDecodePos {M R : Type} [Zero R] [DecidableEq R]
    (k : ℕ) (padInv : List R → Option M) (blks : List R) : Option (M × Fin (k + 1)) :=
  let rev := blks.reverse
  let core := (rev.dropWhile (fun x => decide (x = 0))).reverse
  let j := (rev.takeWhile (fun x => decide (x = 0))).length
  if hj : j < k + 1 then
    (padInv core).map fun m => (m, ⟨j, hj⟩)
  else none

theorem spongeDecodePos_eq_some_iff {M R : Type} [Zero R] [DecidableEq R]
    {pad : M → List R} (hpad : IsSpongePadding pad)
    {padInv : List R → Option M} (hpadInv : ∀ blks m, padInv blks = some m ↔ pad m = blks)
    (k : ℕ) (blks : List R) (m : M) (j : Fin (k + 1)) :
    spongeDecodePos k padInv blks = some (m, j) ↔ blks = pad m ++ List.replicate j.val 0 := by
  constructor
  · intro h
    dsimp only [spongeDecodePos] at h
    split_ifs at h with hj
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨m', hm', rfl, rfl⟩ := h
    rw [(hpadInv _ _).mp hm', spongeStripZeros_reconstruct]
  · rintro rfl
    obtain ⟨hcore, hjlen⟩ :=
      spongeStripZeros_append_replicate (pad m) (hpad.ne_nil m) (hpad.last_ne_zero m) j.val
    dsimp only [spongeDecodePos]
    simp only [hjlen, j.isLt, ↓reduceDIte, hcore, (hpadInv _ _).mpr rfl, Option.map_some, Fin.eta]

theorem spongePad_replicate_inj {M R : Type} [Zero R]
    {pad : M → List R} (hpad : IsSpongePadding pad) {m₁ m₂ : M} {j₁ j₂ : ℕ}
    (h : pad m₁ ++ List.replicate j₁ 0 = pad m₂ ++ List.replicate j₂ 0) :
    m₁ = m₂ ∧ j₁ = j₂ := by
  classical
  obtain ⟨hc1, hj1⟩ :=
    spongeStripZeros_append_replicate (pad m₁) (hpad.ne_nil m₁) (hpad.last_ne_zero m₁) j₁
  obtain ⟨hc2, hj2⟩ :=
    spongeStripZeros_append_replicate (pad m₂) (hpad.ne_nil m₂) (hpad.last_ne_zero m₂) j₂
  rw [h] at hc1 hj1
  exact ⟨hpad.injective (hc1.symm.trans hc2), hj1.symm.trans hj2⟩

/-! ### `pad10*` is sponge-compliant and computably decodable -/

/-- The `pad10*` block-padding function `msg ↦ toBlocks r (pad10star r msg)`. -/
@[expose] def spongePad10Star (r : ℕ) (msg : List Bool) : List (BitString r) :=
  BitString.toBlocks r (BitString.pad10star r msg)

/-- `pad10*` satisfies `IsSpongePadding` for every positive rate `r > 0`. -/
theorem isSpongePadding_pad10star {r : ℕ} (hr : 0 < r) : IsSpongePadding (spongePad10Star r) where
  ne_nil := BitString.toBlocks_pad10star_ne_nil hr
  injective := BitString.toBlocks_pad10star_injective hr
  last_ne_zero msg hzero := by
    dsimp only [spongePad10Star] at hzero
    have hidx : msg.length / r < (BitString.pad10star r msg).length / r := by
      rw [BitString.length_pad10star_div hr]
      omega
    have hlast_eq : (BitString.toBlocks r (BitString.pad10star r msg)).getLast
        (BitString.toBlocks_pad10star_ne_nil hr msg) =
        (BitString.padBlocks r (BitString.pad10star r msg).length
          (BitString.pad10star r msg))[msg.length / r]'(by simpa using hidx) := by
      rw [List.getLast_eq_getElem]
      congr 1
      simp [BitString.length_pad10star_div hr]
    have hbit := congrFun (hlast_eq.symm.trans hzero) ⟨msg.length % r, Nat.mod_lt _ hr⟩
    rw [BitString.padBlocks_getElem_apply r _ _ _ hidx] at hbit
    have hpos : msg.length / r * r + msg.length % r = msg.length := by
      rw [Nat.mul_comm]
      exact Nat.div_add_mod msg.length r
    rw [hpos, BitString.getD_pad10star, List.getD_eq_getElem?_getD] at hbit
    simp at hbit

/-- Exact computable partial inverse to `spongePad10Star r`. -/
@[expose] def spongeUnpad10Star (r : ℕ) (blks : List (BitString r)) : Option (List Bool) :=
  let bits := blks.flatMap List.ofFn
  match bits.reverse.dropWhile (fun b => !b) with
  | true :: revMsg =>
    let msg := revMsg.reverse
    if blks = spongePad10Star r msg then some msg else none
  | _ => none

private theorem dropWhile_not_replicate_false (k : ℕ) (xs : List Bool) :
    (List.replicate k false ++ true :: xs).dropWhile (fun b => !b) = true :: xs := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, ih]

theorem spongeUnpad10Star_eq_some_iff {r : ℕ} (hr : 0 < r) (blks : List (BitString r))
    (msg : List Bool) :
    spongeUnpad10Star r blks = some msg ↔ spongePad10Star r msg = blks := by
  constructor
  · intro h
    dsimp only [spongeUnpad10Star] at h
    split at h
    · split_ifs at h with heq
      cases h
      exact heq.symm
    · cases h
  · rintro rfl
    dsimp only [spongeUnpad10Star]
    rw [show (spongePad10Star r msg).flatMap List.ofFn = BitString.pad10star r msg from
      BitString.flatMap_ofFn_toBlocks (BitString.dvd_length_pad10star hr msg),
      BitString.pad10star, List.reverse_append, List.reverse_cons, List.reverse_replicate,
      List.append_assoc, List.singleton_append, dropWhile_not_replicate_false]
    simp only [List.reverse_reverse, ↓reduceIte]

/-! ### Oracle sponge constructions and bridge to `Cslib.Crypto.Sponge` -/

private def spongeAbsorbOracle {R C : Type} [AddGroup R] [Zero C] :
    R × C → List R → OracleComp (fun _ : R × C => R × C) (R × C)
  | st, [] => pure st
  | st, b :: bs => do
    let st' ← OracleComp.query (st.1 + b, st.2)
    spongeAbsorbOracle st' bs

private def spongeSqueezeOracle {R C : Type} :
    (k : ℕ) → R × C → OracleComp (fun _ : R × C => R × C) (Fin (k + 1) → R)
  | 0, st => pure fun _ => st.1
  | k + 1, st => do
    let st' ← OracleComp.query st
    let rest ← spongeSqueezeOracle k st'
    pure (Fin.cons st.1 rest)

private def spongeSqueezeEval {R C : Type} (f : R × C → R × C) :
    (k : ℕ) → R × C → Fin (k + 1) → R
  | 0, st => fun _ => st.1
  | k + 1, st => Fin.cons st.1 (spongeSqueezeEval f k (f st))

/-- Functional sponge hash emitting `k + 1` rate blocks. -/
def spongeEval {M R C : Type} [AddGroup R] [Zero C]
    (f : R × C → R × C) (pad : M → List R) (k : ℕ) (m : M) : Fin (k + 1) → R :=
  spongeSqueezeEval f k (Cslib.Crypto.Sponge.absorb f (pad m))

private theorem interpret_spongeAbsorbOracle_pure {R C : Type} [AddGroup R] [Zero C]
    (f : R × C → R × C) (st : R × C) (bs : List R) :
    interpret (fun p => PMF.pure (f p)) (spongeAbsorbOracle st bs) =
      PMF.pure (bs.foldl (absorbStep f) st) := by
  induction bs generalizing st with
  | nil => rfl
  | cons b bs ih =>
    simp only [spongeAbsorbOracle, List.foldl_cons, absorbStep, interpret_bind, interpret_query,
      PMF.monad_bind_eq_bind, PMF.pure_bind, ih]

private theorem interpret_spongeSqueezeOracle_pure {R C : Type} (f : R × C → R × C) (k : ℕ)
    (st : R × C) :
    interpret (fun p => PMF.pure (f p)) (spongeSqueezeOracle k st) =
      PMF.pure (spongeSqueezeEval f k st) := by
  induction k generalizing st with
  | zero => rfl
  | succ k ih =>
    simp only [spongeSqueezeOracle, spongeSqueezeEval, interpret_bind, interpret_query,
      interpret_pure, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.pure_bind, ih]

private theorem spongeSqueezeEval_eq_foldl_zeros {R C : Type} [AddGroup R]
    (f : R × C → R × C) (k : ℕ) (st : R × C) (j : Fin (k + 1)) :
    spongeSqueezeEval f k st j = ((List.replicate j.val (0 : R)).foldl (absorbStep f) st).1 := by
  induction k generalizing st with
  | zero =>
    simp only [spongeSqueezeEval, Fin.val_eq_zero, List.replicate_zero, List.foldl_nil]
  | succ k ih =>
    refine Fin.cases rfl (fun i => ?_) j
    simp only [spongeSqueezeEval, Fin.cons_succ, Fin.val_succ, List.replicate_succ,
      List.foldl_cons, absorbStep, add_zero, ih (f st) i]

/-- Each coordinate `j` of `spongeEval f pad k m` is the rate output after absorbing `pad m`
followed by `j` zero blocks. -/
theorem spongeEval_eq_absorb_fst {M R C : Type} [AddGroup R] [Zero C]
    (f : R × C → R × C) (pad : M → List R) (k : ℕ) (m : M) (j : Fin (k + 1)) :
    spongeEval f pad k m j = (absorb f (pad m ++ List.replicate j.val 0)).1 := by
  rw [spongeEval, spongeSqueezeEval_eq_foldl_zeros, absorb_append]

private theorem list_ofFn_spongeEval_eq_hashBlocks {M R C : Type} [AddGroup R] [Zero C]
    (f : R × C → R × C) (pad : M → List R) (k : ℕ) (m : M) :
    List.ofFn (spongeEval f pad k m) = hashBlocks f Prod.fst (k + 1) (pad m) := by
  have hsq : ∀ (n : ℕ) (st : R × C),
      List.ofFn (spongeSqueezeEval f n st) = squeeze f Prod.fst (n + 1) st := by
    intro n
    induction n with
    | zero =>
      intro st
      simp [spongeSqueezeEval, squeeze]
    | succ n ih =>
      intro st
      rw [spongeSqueezeEval, squeeze, List.ofFn_succ, Fin.cons_zero]
      simp only [Fin.cons_succ, ih]
  exact hsq k (absorb f (pad m))

/-- Bridge between `spongeEval` with `spongePad10Star` and `Cslib.Crypto.Sponge.hash`. -/
theorem list_ofFn_spongeEval_pad10star_eq_hash {r c : ℕ}
    (f : BitString r × BitString c → BitString r × BitString c) (k : ℕ) (msg : List Bool) :
    List.ofFn (spongeEval f (spongePad10Star r) k msg) =
      Cslib.Crypto.Sponge.hash f Prod.fst (k + 1) msg :=
  list_ofFn_spongeEval_eq_hashBlocks f (spongePad10Star r) k msg

/-- Sponge construction over a random transformation `f : R × C → R × C` emitting `k + 1` rate
blocks. -/
def spongeRFConstruction {M R C : Type} [AddGroup R] [Zero C]
    (pad : M → List R) (k : ℕ) : IndiffConstruction M (Fin (k + 1) → R) (R × C) (R × C) :=
  fun m => do
    let st ← spongeAbsorbOracle (0, 0) (pad m)
    spongeSqueezeOracle k st

/-- Eagerly sampled uniform random bijection `(P, P⁻¹)` on `α` (`PermQuery α → α`). -/
@[expose] noncomputable def indiffEagerUniformPerm (α : Type) [Fintype α] [DecidableEq α] :
    IndiffOracle (PermQuery α) α :=
  indiffEagerOracle (PMF.uniformOfFintype (Equiv.Perm α)) evalPerm

/-- Sponge construction over an invertible random permutation `PermQuery (R × C)` emitting `k + 1`
rate blocks (using only forward permutation queries). -/
def spongeRPConstruction {M R C : Type} [AddGroup R] [Zero C]
    (pad : M → List R) (k : ℕ) :
    IndiffConstruction M (Fin (k + 1) → R) (PermQuery (R × C)) (R × C) :=
  fun m => liftForward (spongeRFConstruction pad k m)

theorem interpret_spongeRFConstruction_pure {M R C : Type} [AddGroup R] [Zero C]
    (f : R × C → R × C) (pad : M → List R) (k : ℕ) (m : M) :
    interpret (fun p => PMF.pure (f p)) (spongeRFConstruction pad k m) =
      PMF.pure (spongeEval f pad k m) := by
  simp only [spongeRFConstruction, interpret_bind, interpret_spongeAbsorbOracle_pure,
    PMF.monad_bind_eq_bind, PMF.pure_bind, interpret_spongeSqueezeOracle_pure]
  rfl

theorem interpret_spongeRPConstruction_pure {M R C : Type} [AddGroup R] [Zero C]
    (eval : PermQuery (R × C) → R × C) (pad : M → List R) (k : ℕ) (m : M) :
    interpret (fun q => PMF.pure (eval q)) (spongeRPConstruction pad k m) =
      PMF.pure (spongeEval (fun x => eval (.forward x)) pad k m) := by
  simp only [spongeRPConstruction, liftForward, interpret_interpret, interpret_query]
  exact interpret_spongeRFConstruction_pure (fun x => eval (.forward x)) pad k m

/-- Primitive-call cost model for Sponge RF: each `H(m)` costs `(pad m).length + k` calls,
and each direct `P(x)` call costs `1`. -/
@[expose] def spongeRFCost {M R C : Type} (pad : M → List R) (k : ℕ) : M ⊕ (R × C) → ℕ
  | .inl m => (pad m).length + k
  | .inr _ => 1

/-- Primitive-call cost model for Sponge RP: each `H(m)` costs `(pad m).length + k` calls,
and each direct `P(.forward x)` or `P(.inverse y)` call costs `1`. -/
@[expose] def spongeRPCost {M R C : Type} (pad : M → List R) (k : ℕ) :
    M ⊕ PermQuery (R × C) → ℕ
  | .inl m => (pad m).length + k
  | .inr _ => 1

/-! ### Explicit capacity-tree sponge simulators (`simSpongeRF` and `simSpongeRP`) -/

/-- State of the sponge indifferentiability simulator: recorded primitive table `table` and
partial capacity map `capTree` assigning `(rate, absorbedBlocks)` to reachable capacities. -/
structure SpongeIndiffSimState (R C : Type) where
  /-- Recorded input-output pairs of the underlying transformation / permutation. -/
  table : List ((R × C) × (R × C))
  /-- For each reachable capacity `c`, the unique `(rate, blockPath)` reaching it. -/
  capTree : C → Option (R × List R)

/-- Update `capTree` upon recording a fresh transition with output `y` along path `blks`. -/
@[expose] def spongeUpdateCapTree {R C : Type} [DecidableEq C]
    (capTree : C → Option (R × List R)) (y : R × C) (blks : List R) : C → Option (R × List R) :=
  match capTree y.2 with
  | some _ => capTree
  | none => Function.update capTree y.2 (some (y.1, blks))

/-- Forward transition shared by `simSpongeRF` and `simSpongeRP`: on a fresh input `x`, if
`capTree x.2 = some (prevR, pref)` and `pref ++ [-prevR + x.1]` decodes to `(m, j)`, query `F(m)`
for the rate part `y_r` while sampling the capacity part `y_c ← U_C` freshly and independently;
otherwise sample `(y_r, y_c) ← U_R × U_C`. -/
@[expose] noncomputable def simSpongeForward {M R C : Type}
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Fintype C] [Nonempty C] [DecidableEq C]
    (k : ℕ) (padInv : List R → Option M) (x : R × C) (st : SpongeIndiffSimState R C) :
    ProbOracleComp (fun _ : M => Fin (k + 1) → R) ((R × C) × SpongeIndiffSimState R C) :=
  match st.table.lookup x with
  | some y => pure (y, st)
  | none =>
    match st.capTree x.2 with
    | some (prevR, pref) =>
      let blks := pref ++ [-prevR + x.1]
      match spongeDecodePos k padInv blks with
      | some (m, j) => do
        let d ← ProbOracleComp.query (spec := fun _ : M => Fin (k + 1) → R) m
        let yc ← ProbOracleComp.sample (ProbComp.uniform C)
        let y : R × C := (d j, yc)
        pure (y, ⟨(x, y) :: st.table, spongeUpdateCapTree st.capTree y blks⟩)
      | none => do
        let yr ← ProbOracleComp.sample (ProbComp.uniform R)
        let yc ← ProbOracleComp.sample (ProbComp.uniform C)
        let y : R × C := (yr, yc)
        pure (y, ⟨(x, y) :: st.table, spongeUpdateCapTree st.capTree y blks⟩)
    | none => do
      let yr ← ProbOracleComp.sample (ProbComp.uniform R)
      let yc ← ProbOracleComp.sample (ProbComp.uniform C)
      let y : R × C := (yr, yc)
      pure (y, ⟨(x, y) :: st.table, st.capTree⟩)

/-- Explicit simulator for Sponge over a random transformation (step after
[BertoniDaemenPeetersVanAssche2008]; unregistered). -/
@[expose] noncomputable def simSpongeRF {M R C : Type}
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    (k : ℕ) (padInv : List R → Option M) :
    IndiffSimulator M (Fin (k + 1) → R) (R × C) (R × C) where
  State := SpongeIndiffSimState R C
  init := ⟨[], fun c => if c = 0 then some (0, []) else none⟩
  sim := simSpongeForward k padInv

/-- Explicit simulator for Sponge over a random permutation (step after
[BertoniDaemenPeetersVanAssche2008]; unregistered): handles
`.forward x` via `simSpongeForward` and `.inverse y` by returning any recorded preimage or
sampling a fresh `(x_r, x_c) ← U_R × U_C`. -/
@[expose] noncomputable def simSpongeRP {M R C : Type}
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    (k : ℕ) (padInv : List R → Option M) :
    IndiffSimulator M (Fin (k + 1) → R) (PermQuery (R × C)) (R × C) where
  State := SpongeIndiffSimState R C
  init := ⟨[], fun c => if c = 0 then some (0, []) else none⟩
  sim q st :=
    match q with
    | .forward x => simSpongeForward k padInv x st
    | .inverse y =>
      match invLookup st.table y with
      | some x => pure (x, st)
      | none => do
        let xr ← ProbOracleComp.sample (ProbComp.uniform R)
        let xc ← ProbOracleComp.sample (ProbComp.uniform C)
        let x : R × C := (xr, xc)
        pure (x, ⟨(x, y) :: st.table, st.capTree⟩)

private theorem simSponge_sampleRC_queryBounded {M R C : Type}
    [Fintype R] [Nonempty R] [Fintype C] [Nonempty C] {k : ℕ}
    (cont : R → C → (R × C) × SpongeIndiffSimState R C) :
    ProbOracleComp.IsQueryBounded
      (spec := fun _ : M => Fin (k + 1) → R)
      (do
        let yr ← ProbOracleComp.sample (ProbComp.uniform R)
        let yc ← ProbOracleComp.sample (ProbComp.uniform C)
        pure (cont yr yc)) 1 :=
  IsCostBounded.mono (n := 0 + (0 + 0)) (m := 1)
    ((ProbOracleComp.IsQueryBounded.sample (spec := fun _ : M => Fin (k + 1) → R)
      (ProbComp.uniform R)).bind fun yr =>
      (ProbOracleComp.IsQueryBounded.sample (spec := fun _ : M => Fin (k + 1) → R)
        (ProbComp.uniform C)).bind fun yc => .pure (cont yr yc) 0) (by decide)

private theorem simSpongeForward_queryBounded {M R C : Type}
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Fintype C] [Nonempty C] [DecidableEq C]
    (k : ℕ) (padInv : List R → Option M) (x : R × C) (st : SpongeIndiffSimState R C) :
    ProbOracleComp.IsQueryBounded (simSpongeForward k padInv x st) 1 := by
  unfold simSpongeForward
  split
  · exact .pure _ 1
  · split
    · dsimp only
      split
      · exact (ProbOracleComp.IsQueryBounded.query (spec := fun _ : M => Fin (k + 1) → R) _).bind
          fun _ => (ProbOracleComp.IsQueryBounded.sample (spec := fun _ : M => Fin (k + 1) → R)
            (ProbComp.uniform C)).bind fun _ => .pure _ 0
      · exact simSponge_sampleRC_queryBounded (k := k) (M := M) fun yr yc =>
          ((yr, yc), ⟨(x, (yr, yc)) :: st.table, spongeUpdateCapTree st.capTree (yr, yc) _⟩)
    · exact simSponge_sampleRC_queryBounded (k := k) (M := M) fun yr yc =>
        ((yr, yc), ⟨(x, (yr, yc)) :: st.table, st.capTree⟩)

/-- `simSpongeRF` makes at most `1` ideal `F`-query per `P`-call
(ignoring private uniform draws). -/
theorem simSpongeRF_queryBounded {M R C : Type}
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    (k : ℕ) (padInv : List R → Option M) :
    (simSpongeRF (M := M) (R := R) (C := C) k padInv).QueryBounded 1 :=
  fun x st => simSpongeForward_queryBounded k padInv x st

/-- `simSpongeRP` makes at most `1` ideal `F`-query per `(P, P⁻¹)` call (`0` on inverse calls, and
at most `1` on forward calls), ignoring private uniform draws. -/
theorem simSpongeRP_queryBounded {M R C : Type}
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    (k : ℕ) (padInv : List R → Option M) :
    (simSpongeRP (M := M) (R := R) (C := C) k padInv).QueryBounded 1 := by
  rintro (x | y) st
  · exact simSpongeForward_queryBounded k padInv x st
  · dsimp only [simSpongeRP]
    split
    · exact .pure _ 1
    · exact simSponge_sampleRC_queryBounded (k := k) (M := M) fun xr xc =>
        ((xr, xc), ⟨((xr, xc), y) :: st.table, st.capTree⟩)

end Cslib.Crypto
