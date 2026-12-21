/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.CostedIR.WordRAM.Repr
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Computability.WordRAM.Width
import CslibFrontier.Tactic.UpdateSimp

/-!
# Persistent AVL map ordering, lookups, and comparator realizations for `CostedIR`

Layers `CostedIR`-specific `(eqE, ltE)` BST ordering (`MapAVL.Ordered`, `MapAVL.Valid`), pure
BST lookup (`MapAVL.get`), the capacity-indexed logarithmic height bound
(`MapAVL.height_le_two_mul_bitLength`), and the compiled comparator code/certificate contracts
(`OrdCode`, `OrdCode.callBank`, `OrdRealization`) onto
the shared `MapAVL` model and `MapAVL.Rep` 6-word arena layout defined in
`CslibFrontier/Computability/CostedIR/WordRAM/Repr.lean`, reusing `AVLTree.HeightConsistent`,
`AVLTree.Balanced`, and `AVLTree.fib_height_le_numNodes_add_one` from
`CslibFrontier/DataStructure/AVLTree/Basic.lean`. Follow-up balanced path-copying rebalancing,
persistent `Set`, and `Expr` compilation are tracked under #2205.

## Main definitions

- `MapAVL.Ordered`, `MapAVL.Valid`: BST ordering with respect to `ltE`, and combined validity with
  `AVLTree.HeightConsistent` and `AVLTree.Balanced`.
- `MapAVL.get`: pure BST lookup on `MapAVL` using `(eqE, ltE)`.
- `OrdCode`, `OrdCode.callBank`: comparator register indices (`eqCode`, `ltCode`, unindexed by
  physical width `w`; width-insensitivity `¬ReadsWidth` belongs to `OrdRealization`) and the
  shared offset-bank call sequence.
- `OrdRealization`: certified Word-RAM comparator contract extending `OrdCode` for `(eqE, ltE)`
  with frontier-growth upper bounds `(eqSpace, ltSpace)` and `¬ReadsWidth` proofs.

## Main results

- `MapAVL.height_le_two_mul_bitLength`: logarithmic AVL height bound
  `t.cachedHeight ≤ 2 * RAM.bitLength cap` for `t.numNodes ≤ cap`, derived from
  `AVLTree.fib_height_le_numNodes_add_one`.
- `MapAVL.Ordered.mapWellFormed`, `MapAVL.Ordered.get_eq_mapLookup`: `MapWellFormed` and lookup
  agreement with `mapLookup` under `LawfulMapOrd`.
- `MapAVL.Rep.to_valRep`: lifting `MapAVL.Rep` and `Ordered` to `ValRep (.map cap k v)`.
- `OrdRealization.callBank_execWithin`: shared register-bank comparator call lemma used by `mGet`
  and follow-up persistent insertion.
-/

public section

namespace Cslib.Computability.CostedIR

open Cslib Cslib.WordRAM
open Cslib.DataStructure (AVLTree)

/-! ## 1. Height Bounds for `MapAVL` -/

namespace MapAVL

section Structure

variable {α β : Type}

private theorem height_le_two_mul_log {t : MapAVL α β}
    (hc : t.HeightConsistent) (hb : t.Balanced) :
    t.cachedHeight ≤ 2 * Nat.log 2 (t.numNodes + 1) :=
  Cslib.ForMathlib.Nat.le_two_mul_log_of_fib_le (AVLTree.fib_height_le_numNodes_add_one hc hb)

/-- Capacity-indexed height bound: `t.numNodes ≤ cap` implies
`t.cachedHeight ≤ 2 * RAM.bitLength cap`. -/
theorem height_le_two_mul_bitLength {t : MapAVL α β}
    (hc : t.HeightConsistent) (hb : t.Balanced) {cap : ℕ} (hcap : t.numNodes ≤ cap) :
    t.cachedHeight ≤ 2 * RAM.bitLength cap := by
  have hlog : Nat.log 2 (t.numNodes + 1) ≤ RAM.bitLength cap := by
    have h1 : t.numNodes + 1 ≤ 2 ^ RAM.bitLength cap :=
      (Nat.add_le_add_right hcap 1).trans (RAM.lt_two_pow_bitLength cap)
    exact (Nat.log_mono_right h1).trans_eq (Nat.log_pow (by decide : 1 < 2) _)
  exact (height_le_two_mul_log hc hb).trans (Nat.mul_le_mul_left 2 hlog)

end Structure

/-! ## 2. Strict-Ordered Trees and Lookups -/

section Ordered

variable {B : Type} {S : SortInterp B} {O : OpSig B} {k v : Ty B}
  {OI : OpsInterp S O} {eqE ltE : Expr O [k, k] .bool}

/-- Strict BST ordering of `t` with respect to `ltE`. -/
@[expose] def Ordered (OI : OpsInterp S O) (ltE : Expr O [k, k] .bool) :
    MapAVL (k.denote S) (v.denote S) → Prop
  | .nil => True
  | .node (k₀, _) _ l r =>
      Ordered OI ltE l ∧ Ordered OI ltE r ∧
      (∀ p ∈ toList l, ltE.eval OI (.cons p.1 (.cons k₀ .nil)) = true) ∧
      (∀ p ∈ toList r, ltE.eval OI (.cons k₀ (.cons p.1 .nil)) = true)

/-- Combined BST-ordering, cached-height, and AVL-balance validity invariant. -/
@[expose] def Valid (OI : OpsInterp S O) (ltE : Expr O [k, k] .bool)
    (t : MapAVL (k.denote S) (v.denote S)) : Prop :=
  Ordered OI ltE t ∧ t.HeightConsistent ∧ t.Balanced

/-- Every `Ordered` tree produces a pairwise strictly increasing in-order entry list. -/
theorem Ordered.pairwise_lt (hord : LawfulMapOrd OI eqE ltE) :
    ∀ {t : MapAVL (k.denote S) (v.denote S)}, Ordered OI ltE t →
      (toList t).Pairwise fun a b => ltE.eval OI (.cons a.1 (.cons b.1 .nil)) = true
  | .nil, _ => .nil
  | .node _ _ l r, ⟨hol, hor, hl, hr⟩ => by
    rw [toList_node, List.pairwise_append]
    refine ⟨Ordered.pairwise_lt hord hol, List.pairwise_cons.2 ⟨hr, Ordered.pairwise_lt hord hor⟩,
      fun a ha b hb => ?_⟩
    rcases List.mem_cons.1 hb with rfl | hb
    · exact hl a ha
    · exact hord.lt_trans _ _ _ (hl a ha) (hr b hb)

/-- Any `MapAVL` whose in-order entry list is pairwise strictly increasing under `ltE` is
`Ordered`. -/
theorem Ordered.of_pairwise_lt :
    ∀ {t : MapAVL (k.denote S) (v.denote S)},
      ((toList t).Pairwise fun a b => ltE.eval OI (.cons a.1 (.cons b.1 .nil)) = true) →
      Ordered OI ltE t
  | .nil, _ => trivial
  | .node (k₀, v₀) _ l r, hp => by
    rw [toList_node, List.pairwise_append] at hp
    obtain ⟨hpl, hpr, hcross⟩ := hp
    rw [List.pairwise_cons] at hpr
    exact ⟨Ordered.of_pairwise_lt hpl, Ordered.of_pairwise_lt hpr.2,
      fun p hp' => hcross p hp' (k₀, v₀) List.mem_cons_self, hpr.1⟩

private theorem Ordered.pairwise_eq_false (hord : LawfulMapOrd OI eqE ltE)
    {t : MapAVL (k.denote S) (v.denote S)} (ht : Ordered OI ltE t) :
    (toList t).Pairwise fun a b => eqE.eval OI (.cons a.1 (.cons b.1 .nil)) = false :=
  (ht.pairwise_lt hord).imp hord.lt_not_eq

private theorem Ordered.pairwise_ne (hord : LawfulMapOrd OI eqE ltE)
    {t : MapAVL (k.denote S) (v.denote S)} (ht : Ordered OI ltE t) :
    (toList t).Pairwise fun a b => a.1 ≠ b.1 :=
  (ht.pairwise_eq_false hord).imp fun {a _} h heq => by
    have := hord.eq_refl a.1; rw [← heq] at h; exact Bool.false_ne_true (h.symm.trans this)

/-- Every `Ordered` tree within capacity satisfies `MapWellFormed` under `LawfulMapOrd`. -/
theorem Ordered.mapWellFormed (hord : LawfulMapOrd OI eqE ltE) {cap : ℕ}
    {t : MapAVL (k.denote S) (v.denote S)} (ht : Ordered OI ltE t) (hcap : t.numNodes ≤ cap) :
    MapWellFormed OI cap eqE (toList t) :=
  ⟨numNodes_eq_length_toList t ▸ hcap, ht.pairwise_eq_false hord⟩

/-- Pure BST lookup on `MapAVL` using `(eqE, ltE)`. -/
@[expose] def get (OI : OpsInterp S O) (eqE ltE : Expr O [k, k] .bool) (key : k.denote S) :
    MapAVL (k.denote S) (v.denote S) → Option (v.denote S)
  | .nil => none
  | .node (k₀, v₀) _ l r =>
    if eqE.eval OI (.cons k₀ (.cons key .nil)) then some v₀
    else if ltE.eval OI (.cons key (.cons k₀ .nil)) then get OI eqE ltE key l
    else get OI eqE ltE key r

/-- On an `Ordered` tree under `LawfulMapOrd`, `MapAVL.get` equals `mapLookup` on its in-order
list. -/
theorem Ordered.get_eq_mapLookup (hord : LawfulMapOrd OI eqE ltE) (key : k.denote S) :
    ∀ {t : MapAVL (k.denote S) (v.denote S)}, Ordered OI ltE t →
      get OI eqE ltE key t = mapLookup OI eqE (toList t) key
  | .nil, _ => rfl
  | .node (k₀, v₀) _ l r, ⟨hol, hor, hl, hr⟩ => by
    rw [get, toList_node, mapLookup_append, mapLookup_cons]
    by_cases heq : eqE.eval OI (.cons k₀ (.cons key .nil)) = true
    · have hl0 := mapLookup_eq_none_of_lt hord fun p hp => by
        have h' := hl p hp; rwa [hord.lt_congr_right p.1 k₀ key heq] at h'
      simp [heq, hl0]
    · have heqf : eqE.eval OI (.cons k₀ (.cons key .nil)) = false :=
        Bool.eq_false_iff.2 heq
      by_cases hlt : ltE.eval OI (.cons key (.cons k₀ .nil)) = true
      · have hr0 := mapLookup_eq_none_of_gt hord fun p hp => hord.lt_trans _ _ _ hlt (hr p hp)
        simp [heqf, hlt, hr0, Ordered.get_eq_mapLookup hord key hol]
      · have hgt : ltE.eval OI (.cons k₀ (.cons key .nil)) = true := by
          rcases hord.trichotomy key k₀ with h | h | h
          · exact absurd h hlt
          · exact absurd ((hord.eq_symm _ _).trans h) heq
          · exact h
        have hl0 := mapLookup_eq_none_of_lt hord fun p hp => hord.lt_trans _ _ _ (hl p hp) hgt
        simp [heqf, hlt, hl0, Ordered.get_eq_mapLookup hord key hor]

end Ordered

/-! ## 3. Lifting `MapAVL.Rep` to `ValRep (.map ...)` -/

section ArenaRep

/-- Every represented `Ordered` tree within capacity (`t.numNodes ≤ cap`) satisfies
`ValRep (.map cap k v)`. -/
theorem Rep.to_valRep {B : Type} {S : SortInterp B} {O : OpSig B} {w hp cap : ℕ}
    {mem : ℕ → ℕ} {BRep : BaseRepr S w} {OI : OpsInterp S O} {k v : Ty B}
    {eqE ltE : Expr O [k, k] .bool} (hord : LawfulMapOrd OI eqE ltE)
    {t : MapAVL (k.denote S) (v.denote S)} {ptr : ℕ}
    (ht : Ordered OI ltE t) (hcap : t.numNodes ≤ cap)
    (hm : Rep w hp mem (ValRep BRep hp mem k) (ValRep BRep hp mem v) t ptr) :
    ValRep BRep hp mem (.map cap k v) (toList t) ptr :=
  ⟨numNodes_eq_length_toList t ▸ hcap, ht.pairwise_ne hord, t.cachedHeight, ⟨t, hm, rfl, rfl⟩⟩

end ArenaRep

end MapAVL

/-! ## 4. Compiled Comparator Contract (`OrdCode`, `OrdRealization`) -/

/-- Comparator register indices and code for persistent map routines, unindexed by physical word
width `w` (width-insensitivity `¬ReadsWidth` belongs to `OrdRealization`, as `eqCode` and `ltCode`
may contain `Op.width`), decoupling code generation (`mGetCode`, `mSetCode`) from width-indexed
execution certificates (`#2205`). -/
structure OrdCode (r : ℕ) where
  /-- Register holding the first key operand. -/
  lhsReg : Fin r
  /-- Register holding the second key operand. -/
  rhsReg : Fin r
  /-- Register receiving the Boolean result (`1` for `true`, `0` for `false`). -/
  resReg : Fin r
  /-- Register holding the append-only arena frontier `hp`. -/
  hpReg : Fin r
  /-- Register holding constant `1`. -/
  oneReg : Fin r
  /-- Compiled equality routine. -/
  eqCode : Code .standard r
  /-- Compiled strict-order routine. -/
  ltCode : Code .standard r

/-- Compiled comparator call sequence at register offset `base`: copy caller `(hp, one, lhsR, rhsR)`
into the comparator bank `Fin.natAdd base`, invoke `eqCode` (`isEq = true`) or `ltCode`
(`isEq = false`), and copy `hp` and the Boolean result out to `(hp, cmp)`. -/
def OrdCode.callBank {base rOrd : ℕ} (C : OrdCode rOrd) (isEq : Bool)
    (hp one lhsR rhsR cmp : Fin (base + rOrd)) : Code .standard (base + rOrd) :=
  let f : Fin rOrd → Fin (base + rOrd) := Fin.natAdd base
  let rHp := f C.hpReg; let rOne := f C.oneReg; let rLhs := f C.lhsReg
  let rRhs := f C.rhsReg; let rRes := f C.resReg
  ram[
    rHp ← hp; rOne ← one; rLhs ← lhsR; rRhs ← rhsR;
    ⟪(cond isEq C.eqCode C.ltCode).rename f⟫;
    hp ← rHp; cmp ← rRes ]

/-- `C.callBank isEq hp one lhsR rhsR cmp` preserves every low register `< base` other than `hp`
and `cmp`. -/
theorem OrdCode.callBank_preserves {base rOrd : ℕ} (C : OrdCode rOrd) (isEq : Bool)
    (hp one lhsR rhsR cmp : Fin (base + rOrd)) {j : Fin (base + rOrd)}
    (hlow : j.val < base ∨ base + rOrd ≤ j.val) (hhp : j ≠ hp) (hcmp : j ≠ cmp) :
    (C.callBank isEq hp one lhsR rhsR cmp).Preserves j := by
  have hf : ∀ u : Fin rOrd, Fin.natAdd base u ≠ j := fun u h => by
    have := congrArg Fin.val h; simp only [Fin.val_natAdd] at this; omega
  have hc : ∀ x : Code .standard rOrd, (x.rename (Fin.natAdd base)).Preserves j := fun x =>
    Code.preserves_rename_of_offset x (Fin.natAdd base) (fun _ => rfl) j hlow
  dsimp only [OrdCode.callBank]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Code.Preserves, Op.dest, hf C.hpReg]
  · simp [Code.Preserves, Op.dest, hf C.oneReg]
  · simp [Code.Preserves, Op.dest, hf C.lhsReg]
  · simp [Code.Preserves, Op.dest, hf C.rhsReg]
  · cases isEq <;> exact hc _
  · simp [Code.Preserves, Op.dest, hhp.symm]
  · simp [Code.Preserves, Op.dest, hcmp.symm]

/-- `C.callBank` never inspects the physical word width `w` when the selected comparator does
not. -/
theorem OrdCode.callBank_not_readsWidth {base rOrd : ℕ} (C : OrdCode rOrd) (isEq : Bool)
    (hp one lhsR rhsR cmp : Fin (base + rOrd))
    (h : ¬(cond isEq C.eqCode C.ltCode).ReadsWidth) :
    ¬(C.callBank isEq hp one lhsR rhsR cmp).ReadsWidth := by
  have hrw : ¬((cond isEq C.eqCode C.ltCode).rename (Fin.natAdd base)).ReadsWidth :=
    mt (Code.readsWidth_rename _ _).mp h
  simp only [OrdCode.callBank, Code.ReadsWidth, Op.ReadsWidth, false_or, or_false]
  exact hrw

/-- `C.callBank` is deterministic (`rand`-free) when the selected comparator is. -/
theorem OrdCode.callBank_isRandFree {base rOrd : ℕ} (C : OrdCode rOrd) (isEq : Bool)
    (hp one lhsR rhsR cmp : Fin (base + rOrd))
    (h : (cond isEq C.eqCode C.ltCode).IsRandFree) :
    (C.callBank isEq hp one lhsR rhsR cmp).IsRandFree :=
  ⟨trivial, trivial, trivial, trivial, Code.isRandFree_rename _ h, trivial, trivial⟩

/-- Compiled instruction count of `C.callBank`. -/
theorem OrdCode.callBank_size {base rOrd : ℕ} (C : OrdCode rOrd) (isEq : Bool)
    (hp one lhsR rhsR cmp : Fin (base + rOrd)) :
    (C.callBank isEq hp one lhsR rhsR cmp).size = (cond isEq C.eqCode C.ltCode).size + 6 := by
  simp only [OrdCode.callBank, Cslib.Program.Code.size, Code.size_rename]
  omega

/-- Certified Word-RAM realization of a map key comparator `(eqE, ltE : Expr O [k, k] .bool)`
under `OI : OpsInterp S O` and `BRep : BaseRepr S w`.

**Register framing convention:** `eq_exec` and `lt_exec` omit an explicit caller-register frame
clause because `eqCode` and `ltCode` own their private register bank `Fin r`; callers embed a
realization at an offset `Fin.natAdd base` into a larger machine register file and obtain
preservation of every register outside the bank via `Cslib.WordRAM.Code.preserves_rename_of_offset`
or `Cslib.WordRAM.Code.preserves_rename_of_forall_ne`. -/
structure OrdRealization {B : Type} {S : SortInterp B} {O : OpSig B}
    (OI : OpsInterp S O) {w : ℕ} (BRep : BaseRepr S w) {k : Ty B}
    (eqE ltE : Expr O [k, k] .bool) (r : ℕ) extends OrdCode r where
  /-- The four input registers `(hpReg, oneReg, lhsReg, rhsReg)` are pairwise distinct. -/
  inputs_nodup : (List.ofFn ![hpReg, oneReg, lhsReg, rhsReg]).Nodup
  /-- Instruction bound for `eqCode`. -/
  eqTime : ℕ
  /-- Instruction bound for `ltCode`. -/
  ltTime : ℕ
  /-- Arena frontier-growth upper bound for `eqCode` (`y.regs hpReg ≤ x.regs hpReg + eqSpace`;
  `PrefixFrame` leaves writes at or above the old frontier unconstrained). -/
  eqSpace : ℕ
  /-- Arena frontier-growth upper bound for `ltCode` (`y.regs hpReg ≤ x.regs hpReg + ltSpace`;
  `PrefixFrame` leaves writes at or above the old frontier unconstrained). -/
  ltSpace : ℕ
  /-- `eqCode` is deterministic (`rand`-free). -/
  eq_isRandFree : eqCode.IsRandFree
  /-- `ltCode` is deterministic (`rand`-free). -/
  lt_isRandFree : ltCode.IsRandFree
  /-- `eqCode` does not inspect the physical word width `w`. -/
  eq_not_readsWidth : ¬eqCode.ReadsWidth
  /-- `ltCode` does not inspect the physical word width `w`. -/
  lt_not_readsWidth : ¬ltCode.ReadsWidth
  /-- Execution certificate for `eqCode`. -/
  eq_exec : ∀ (x : Data r) (a b : k.denote S) (W : ℕ),
    1 ≤ x.regs hpReg →
    x.regs oneReg = 1 →
    k.Fits S W a →
    k.Fits S W b →
    eqE.staticWidth W ≤ w →
    ValRep BRep (x.regs hpReg) x.mem k a (x.regs lhsReg) →
    ValRep BRep (x.regs hpReg) x.mem k b (x.regs rhsReg) →
    Fits w (x.regs hpReg + eqSpace) →
    ∃ y, ExecWithin w eqCode x y eqTime ∧
      PrefixFrame (x.regs hpReg) (x.regs hpReg) (y.regs hpReg) x.mem y.mem ∧
      y.regs hpReg ≤ x.regs hpReg + eqSpace ∧
      y.regs resReg = (if eqE.eval OI (.cons a (.cons b .nil)) then 1 else 0)
  /-- Execution certificate for `ltCode`. -/
  lt_exec : ∀ (x : Data r) (a b : k.denote S) (W : ℕ),
    1 ≤ x.regs hpReg →
    x.regs oneReg = 1 →
    k.Fits S W a →
    k.Fits S W b →
    ltE.staticWidth W ≤ w →
    ValRep BRep (x.regs hpReg) x.mem k a (x.regs lhsReg) →
    ValRep BRep (x.regs hpReg) x.mem k b (x.regs rhsReg) →
    Fits w (x.regs hpReg + ltSpace) →
    ∃ y, ExecWithin w ltCode x y ltTime ∧
      PrefixFrame (x.regs hpReg) (x.regs hpReg) (y.regs hpReg) x.mem y.mem ∧
      y.regs hpReg ≤ x.regs hpReg + ltSpace ∧
      y.regs resReg = (if ltE.eval OI (.cons a (.cons b .nil)) then 1 else 0)

/-- Shared helper for calling an `OrdRealization` comparator (`isEq = true` for `eqCode`,
`isEq = false` for `ltCode`) in an offset register bank `Fin.natAdd base`, charging `T + 6`
instructions, framing `mem` via `PrefixFrame`, writing the Boolean output into `cmp`, and
preserving all other low registers `< base`. -/
theorem OrdRealization.callBank_execWithin {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {w base rOrd W : ℕ} {BRep : BaseRepr S w} {k : Ty B}
    {eqE ltE : Expr O [k, k] .bool} (R : OrdRealization OI BRep eqE ltE rOrd) (isEq : Bool)
    (hp one lhsR rhsR cmp : Fin (base + rOrd)) (a b : k.denote S) (x : Data (base + rOrd))
    (hhp0 : hp.val < base) (hone0 : one.val < base) (hlhs0 : lhsR.val < base)
    (hrhs0 : rhsR.val < base) (hhpCmp : hp ≠ cmp)
    (hpos : 1 ≤ x.regs hp) (hone : x.regs one = 1)
    (haFits : k.Fits S W a) (hbFits : k.Fits S W b)
    (hW : cond isEq (eqE.staticWidth W) (ltE.staticWidth W) ≤ w)
    (hSpace : Fits w (x.regs hp + cond isEq R.eqSpace R.ltSpace))
    (haRep : ValRep BRep (x.regs hp) x.mem k a (x.regs lhsR))
    (hbRep : ValRep BRep (x.regs hp) x.mem k b (x.regs rhsR)) :
    let bVal := cond isEq (eqE.eval OI (.cons a (.cons b .nil)))
      (ltE.eval OI (.cons a (.cons b .nil)))
    ∃ y, ExecWithin w (R.toOrdCode.callBank isEq hp one lhsR rhsR cmp) x y
        (cond isEq R.eqTime R.ltTime + 6) ∧
      PrefixFrame (x.regs hp) (x.regs hp) (y.regs hp) x.mem y.mem ∧
      y.regs hp ≤ x.regs hp + cond isEq R.eqSpace R.ltSpace ∧
      y.regs cmp = (if bVal then 1 else 0) ∧
      ∀ j : Fin (base + rOrd), j.val < base → j ≠ hp → j ≠ cmp → y.regs j = x.regs j := by
  intro bVal
  let f : Fin rOrd → Fin (base + rOrd) := Fin.natAdd base
  have hf : Function.Injective f := Fin.natAdd_injective rOrd base
  have hlow (u : Fin rOrd) {j : Fin (base + rOrd)} (hj : j.val < base) : f u ≠ j := fun h => by
    have := congrArg Fin.val h; simp [f] at this; omega
  have hnd : ∀ i j : Fin 4, i ≠ j →
      f (![R.hpReg, R.oneReg, R.lhsReg, R.rhsReg] i) ≠
        f (![R.hpReg, R.oneReg, R.lhsReg, R.rhsReg] j) :=
    fun i j hij e => hij (List.nodup_ofFn.1 R.inputs_nodup (hf e))
  have h01 : f R.hpReg ≠ f R.oneReg := hnd 0 1 (by decide)
  have h02 : f R.hpReg ≠ f R.lhsReg := hnd 0 2 (by decide)
  have h03 : f R.hpReg ≠ f R.rhsReg := hnd 0 3 (by decide)
  have h12 : f R.oneReg ≠ f R.lhsReg := hnd 1 2 (by decide)
  have h13 : f R.oneReg ≠ f R.rhsReg := hnd 1 3 (by decide)
  have h23 : f R.lhsReg ≠ f R.rhsReg := hnd 2 3 (by decide)
  have hspec : ∀ (z : Data rOrd),
      1 ≤ z.regs R.hpReg → z.regs R.oneReg = 1 →
      ValRep BRep (z.regs R.hpReg) z.mem k a (z.regs R.lhsReg) →
      ValRep BRep (z.regs R.hpReg) z.mem k b (z.regs R.rhsReg) →
      Fits w (z.regs R.hpReg + cond isEq R.eqSpace R.ltSpace) →
      ∃ b', ExecWithin w (cond isEq R.eqCode R.ltCode) z b' (cond isEq R.eqTime R.ltTime) ∧
        PrefixFrame (z.regs R.hpReg) (z.regs R.hpReg) (b'.regs R.hpReg) z.mem b'.mem ∧
        b'.regs R.hpReg ≤ z.regs R.hpReg + cond isEq R.eqSpace R.ltSpace ∧
        b'.regs R.resReg = (if bVal then 1 else 0) := by
    cases isEq
    · exact fun z h1 h2 h3 h4 h5 => R.lt_exec z a b W h1 h2 haFits hbFits hW h3 h4 h5
    · exact fun z h1 h2 h3 h4 h5 => R.eq_exec z a b W h1 h2 haFits hbFits hW h3 h4 h5
  dsimp only [OrdCode.callBank]
  wram_exec
  wram_call (hspec _) renamed hf with y ⟨⟨hext, hsp, hres⟩, hframe⟩
  · wram_exec
    have hres_hp : f R.resReg ≠ hp := hlow R.resReg hhp0
    have hl0 : x.regs hp = ((((x.set (f R.hpReg) (x.regs hp)).set (f R.oneReg) (x.regs one)).set
        (f R.lhsReg) (x.regs lhsR)).set (f R.rhsReg) (x.regs rhsR)).regs (f R.hpReg) := by
      update_simp
    refine ⟨?_, ?_, ?_, fun j hj jhp jcmp => ?_⟩
    · wram_simp [hres_hp]; exact hl0 ▸ hext
    · wram_simp [hres_hp]; exact hl0 ▸ hsp
    · wram_simp [hres_hp]; exact hres
    · wram_simp [jcmp, jhp, hframe j (hlow · hj), (hlow R.rhsReg hj).symm,
        (hlow R.lhsReg hj).symm, (hlow R.oneReg hj).symm, (hlow R.hpReg hj).symm]

end Cslib.Computability.CostedIR
