/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.BoundedExec
import Mathlib.Tactic.FinCases

/-!
# Four-Russians Lookup-Table Predicates

Original formalization infrastructure adapting `[BenderFarachColtonKuszmaulKuszmaulLiu2022]`
(`arXiv:2111.00602v2`, Section 4.1, p. 24) to the Word-RAM hierarchy without `n`-padded
predicates or implicit `w = O(log n)` assumptions.

## Main definitions

* `Cslib.WordRAM.FourRussians.BitOp`: width-indexed pure bit operation `(k : ℕ) → Fin (2 ^ k) → ℕ`.
* `Cslib.WordRAM.FourRussians.extendBitOps`, `Cslib.WordRAM.FourRussians.baseHomExtendBitOps`,
  `Cslib.WordRAM.FourRussians.exactSimulatesExtendBitOps`,
  `Cslib.WordRAM.FourRussians.capBitOps`: fixed-family `BitOp` basis extension, base-basis
  inclusion homomorphism, canonical `Basis.exact` simulation into `extendBitOps .standard`, and
  runtime input-width cap morphism.
* `Cslib.WordRAM.FourRussians.CompatibleAt`, `Cslib.WordRAM.FourRussians.LookupTableCompatible`:
  `n`-free single-exponent compatibility predicate.
* `Cslib.WordRAM.FourRussians.FriendlyAt`, `Cslib.WordRAM.FourRussians.LookupTableFriendly`,
  `Cslib.WordRAM.FourRussians.FullWordFriendly`,
  `Cslib.WordRAM.FourRussians.NonAdaptiveFriendly`: adaptive, width-1, and 1-round parallel
  fixed-family sub-table reducibility predicates.

## Main results

* `Cslib.WordRAM.FourRussians.capBitOps_isRegOnly`,
  `Cslib.WordRAM.FourRussians.capBitOps_readsWidth`: register-only and word-width-read
  preservation for `capBitOps`.
* `Cslib.WordRAM.FourRussians.LookupTableCompatible.of_exact`: constructor for
  `LookupTableCompatible` from structured `Code .exact` programs.
* `Cslib.WordRAM.FourRussians.NonAdaptiveFriendly.toLookupTableFriendly`: sequential lowering of
  1-round parallel queries into `LookupTableFriendly`.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, W. Kuszmaul, and Mingmou Liu, *On the Optimal
  Time/Space Tradeoff for Hash Tables*][BenderFarachColtonKuszmaulKuszmaulLiu2022]
-/

public section

namespace Cslib.WordRAM.FourRussians

open Cslib.WordRAM

/-! ## Width-indexed bit operations -/

/-- Width-indexed bit operation taking an explicit bit width `k` and a `k`-bit argument
`Fin (2 ^ k)` without implicit zero-padding. -/
abbrev BitOp : Type := (k : ℕ) → Fin (2 ^ k) → ℕ

/-! ## Extending bases with a fixed finite family of bit operations -/

/-- Extend a basis `B` with `q` pure `BitOp` operations invoked with arguments `![k, x]`,
optionally capped per operation to `k ≤ kMax` when `caps? i = some kMax`. None of the added
operations reads the word size. -/
@[expose] def extendBitOps (B : Basis) {q : ℕ} (ops : Fin q → BitOp)
    (caps? : Fin q → Option ℕ := fun _ => none) : Basis where
  Op := B.Op ⊕ Fin q
  Arity
    | .inl f => B.Arity f
    | .inr _ => 2
  ReadsWidth
    | .inl f => B.ReadsWidth f
    | .inr _ => False
  decReadsWidth f :=
    match f with
    | .inl g => inferInstanceAs (Decidable (B.ReadsWidth g))
    | .inr _ => isFalse id
  interp w
    | .inl f, a => B.interp w f a
    | .inr i, a =>
        if h : ((caps? i).all fun x => decide (a 0 ≤ x)) = true ∧ a 1 < 2 ^ a 0 then
          some (ops i (a 0) ⟨a 1, h.2⟩)
        else none
  interp_mono_of_not_readsWidth f hf {_ _} hw {_ _} h hv := by
    cases f with
    | inl g => exact B.interp_mono_of_not_readsWidth g hf hw h hv
    | inr _ => exact h

/-- Exact characterization of `extendBitOps` evaluation on an appended `BitOp` `.inr i`. -/
theorem extendBitOps_interp_inr_eq_some {B : Basis} {q w : ℕ} {ops : Fin q → BitOp}
    {caps? : Fin q → Option ℕ} {i : Fin q} {args : Fin 2 → ℕ} {v : ℕ} :
    (extendBitOps B ops caps?).interp w (.inr i) args = some v ↔
      (∀ cap, caps? i = some cap → args 0 ≤ cap) ∧
        ∃ hx : args 1 < 2 ^ args 0, ops i (args 0) ⟨args 1, hx⟩ = v := by
  dsimp only [extendBitOps]
  constructor
  · intro h
    split_ifs at h with hc
    exact ⟨fun cap hcap => of_decide_eq_true (by simpa [hcap] using hc.1), hc.2, Option.some.inj h⟩
  · rintro ⟨hcap, hx, rfl⟩
    have hall : ((caps? i).all fun m => decide (args 0 ≤ m)) = true := by
      cases hc : caps? i with
      | none => rfl
      | some kMax => exact decide_eq_true (hcap kMax hc)
    exact dite_eq_left_of_eq_true (eq_true ⟨hall, hx⟩)

/-- Forward evaluation of an appended `BitOp` `.inr i` on `![k, x]` when `k` obeys `caps? i` and
`x < 2 ^ k`. -/
theorem extendBitOps_interp_inr_eq {B : Basis} {q w k x : ℕ}
    {ops : Fin q → BitOp} {caps? : Fin q → Option ℕ} {i : Fin q}
    (hcap : ∀ kMax, caps? i = some kMax → k ≤ kMax) (hx : x < 2 ^ k) :
    (extendBitOps B ops caps?).interp w (.inr i) ![k, x] = some (ops i k ⟨x, hx⟩) :=
  extendBitOps_interp_inr_eq_some.mpr ⟨hcap, hx, rfl⟩

/-- Canonical inclusion homomorphism from `B` into `extendBitOps B ops caps?`. -/
@[expose] def baseHomExtendBitOps (B : Basis) {q : ℕ} (ops : Fin q → BitOp)
    (caps? : Fin q → Option ℕ := fun _ => none) : B.Hom (extendBitOps B ops caps?) where
  toFun := Sum.inl
  arity_eq _ := rfl
  preserves _ _ _ := rfl
  readsWidth_of_map _ h := h

/-- Canonical defined-evaluation simulation of `Basis.exact` into
`extendBitOps .standard ops caps?`, composing `Basis.Simulates.exactStandard` with
`baseHomExtendBitOps`. -/
@[expose] def exactSimulatesExtendBitOps {q : ℕ} (ops : Fin q → BitOp)
    (caps? : Fin q → Option ℕ := fun _ => none) :
    Basis.Simulates .exact (extendBitOps .standard ops caps?) :=
  (Basis.Simulates.ofHom (baseHomExtendBitOps .standard ops caps?)).comp .exactStandard

private theorem code_map_comp_eq {I₁ I₂ I₃ C : Type} {f : I₁ → I₂} {g : I₂ → I₃}
    {h : I₁ → I₃} (hfg : ∀ o, g (f o) = h o) :
    ∀ c : Cslib.Program.Code I₁ C,
      Cslib.Program.Code.map g id (Cslib.Program.Code.map f id c) =
        Cslib.Program.Code.map h id c
  | .op o => congrArg Cslib.Program.Code.op (hfg o)
  | .skip => rfl
  | .seq _ _ =>
    congrArg₂ Cslib.Program.Code.seq (code_map_comp_eq hfg _) (code_map_comp_eq hfg _)
  | .branch _ _ _ =>
    congrArg₂ (Cslib.Program.Code.branch _) (code_map_comp_eq hfg _) (code_map_comp_eq hfg _)
  | .loop _ _ => congrArg (Cslib.Program.Code.loop _) (code_map_comp_eq hfg _)
  | .loopUntil _ _ => congrArg (Cslib.Program.Code.loopUntil _) (code_map_comp_eq hfg _)

/-- Enforce runtime cap `k ≤ kMax` on all `BitOp` calls of an uncapped structured program without
changing its instruction structure or size. -/
@[expose] def capBitOps {B : Basis} {q r : ℕ} {ops : Fin q → BitOp} (kMax : ℕ) :
    Code (extendBitOps B ops (fun _ => none)) r →
      Code (extendBitOps B ops (fun _ => some kMax)) r :=
  Cslib.Program.Code.map
    (Sum.map (fun
      | .const d v => .const d v
      | .copy d s => .copy d s
      | .alu f d args => .alu f d args
      | .load d a => .load d a
      | .store a s => .store a s) id) id

/-- `capBitOps` preserves register-only code. -/
theorem capBitOps_isRegOnly {B : Basis} {q r : ℕ} {ops : Fin q → BitOp} (kMax : ℕ)
    (c : Code (extendBitOps B ops (fun _ => none)) r) :
    IsRegOnlyCode (capBitOps kMax c) ↔ IsRegOnlyCode c := by
  induction c with
  | op o =>
    simp only [capBitOps, Cslib.Program.Code.map, Sum.map]
    cases o <;> rfl
  | skip | rand => rfl
  | seq _ _ ih₁ ih₂ => exact and_congr ih₁ ih₂
  | branch _ _ _ ih₁ ih₂ => exact and_congr ih₁ ih₂
  | loop _ _ ih | loopUntil _ _ ih => exact ih

/-- `capBitOps` preserves word-width reads. -/
theorem capBitOps_readsWidth {B : Basis} {q r : ℕ} {ops : Fin q → BitOp} (kMax : ℕ)
    (c : Code (extendBitOps B ops (fun _ => none)) r) :
    (capBitOps kMax c).ReadsWidth ↔ c.ReadsWidth := by
  induction c with
  | op o =>
    simp only [capBitOps, Cslib.Program.Code.map, Sum.map]
    cases o <;> rfl
  | skip | rand => rfl
  | seq _ _ ih₁ ih₂ => exact or_congr ih₁ ih₂
  | branch _ _ _ ih₁ ih₂ => exact or_congr ih₁ ih₂
  | loop _ _ ih | loopUntil _ _ ih => exact ih

private theorem capBitOps_seq {B : Basis} {q r : ℕ} {ops : Fin q → BitOp} (kMax : ℕ)
    (c₁ c₂ : Code (extendBitOps B ops (fun _ => none)) r) :
    capBitOps kMax (.seq c₁ c₂) = .seq (capBitOps kMax c₁) (capBitOps kMax c₂) := rfl

/-! ## Single-exponent lookup-table compatibility -/

/-- `f` is lookup-table compatible at exponent `c` (`2 ≤ c`) if a fixed width-blind standard
Word-RAM program computes `f k x` at virtual width `c * (k + 1)` in at most `2 ^ (c * (k + 1))`
steps on `.init [k, x.val]`. -/
@[expose] def CompatibleAt (c : ℕ) (f : BitOp) : Prop :=
  2 ≤ c ∧ ∃ (r : ℕ) (p : Program .standard r), ¬p.ReadsWidth ∧
    ∀ k (x : Fin (2 ^ k)), ∃ t ≤ 2 ^ (c * (k + 1)),
      Executes (c * (k + 1)) p (.init [k, x.val]) (f k x) t

/-- The pair input `[k, x.val]` satisfies `InputFits` at width `c * (k + 1)` whenever `2 ≤ c`. -/
theorem inputFits_pair_of_le {c k : ℕ} (hc : 2 ≤ c) (x : Fin (2 ^ k)) :
    InputFits (c * (k + 1)) [k, x.val] := by
  have h2le : 2 ≤ c * (k + 1) := by nlinarith
  have hlen : [k, x.val].length < 2 ^ (c * (k + 1)) := by
    have h4 : (4 : ℕ) ≤ 2 ^ (c * (k + 1)) := by
      simpa using Nat.pow_le_pow_right two_pos h2le
    change 2 < 2 ^ (c * (k + 1))
    omega
  refine ⟨hlen, fun v hv => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl
  · exact Nat.lt_two_pow_self.trans_le
      (Nat.pow_le_pow_right two_pos (by nlinarith))
  · exact x.isLt.trans_le (Nat.pow_le_pow_right two_pos (by nlinarith))

/-- Enlarging the exponent `c ≤ c'` preserves `CompatibleAt`. -/
theorem CompatibleAt.mono {c c' : ℕ} {f : BitOp} (hf : CompatibleAt c f) (hc : c ≤ c') :
    CompatibleAt c' f := by
  refine ⟨hf.1.trans hc, ?_⟩
  obtain ⟨r, p, hnw, hrun⟩ := hf.2
  refine ⟨r, p, hnw, fun k x => ?_⟩
  obtain ⟨t, ht, hex⟩ := hrun k x
  have hw : c * (k + 1) ≤ c' * (k + 1) := Nat.mul_le_mul_right (k + 1) hc
  exact ⟨t, ht.trans (Nat.pow_le_pow_right two_pos hw), hex.mono_width hnw hw⟩

/-- Any operation compatible at exponent `c` outputs values strictly below `2 ^ (c * (k + 1))`. -/
theorem CompatibleAt.output_lt {c : ℕ} {f : BitOp} (hf : CompatibleAt c f)
    (k : ℕ) (x : Fin (2 ^ k)) : f k x < 2 ^ (c * (k + 1)) := by
  obtain ⟨r, p, _, hrun⟩ := hf.2
  obtain ⟨t, _, hex⟩ := hrun k x
  exact hex.fits_init (inputFits_pair_of_le hf.1 x)

/-- `f` is lookup-table compatible if it is `CompatibleAt c f` for some `c`. -/
@[expose] def LookupTableCompatible (f : BitOp) : Prop := ∃ c, CompatibleAt c f

/-- Build `LookupTableCompatible` from a structured `Code .exact` program running in at most
`2 ^ (c * (k + 1))` steps (lifted internally to exponent `max c 2 + 1`). -/
theorem LookupTableCompatible.of_exact {f : BitOp} {c r : ℕ} (p : Code .exact r)
    (out : Fin r) (hnw : ¬p.ReadsWidth)
    (he : ∀ k (x : Fin (2 ^ k)),
      ∃ y, ExecWithin (c * (k + 1)) p (.init [k, x.val]) y (2 ^ (c * (k + 1))) ∧
        y.regs out = f k x) : LookupTableCompatible f := by
  let p' : Code .standard r := p.mapSimulates .exactStandard
  have hnw' : ¬p'.ReadsWidth := fun h => hnw (Code.readsWidth_of_mapSimulates .exactStandard h)
  have hnwP : ¬(p'.program out).ReadsWidth := Code.not_readsWidth_program hnw' out
  let c' := max c 2 + 1
  refine ⟨c', by omega, r, p'.program out, hnwP, fun k x => ?_⟩
  obtain ⟨y, ⟨n, hn, hex⟩, hreg⟩ := he k x
  have hex' := ((hex.mapSimulates .exactStandard).executes out).mono_width hnwP
    (Nat.mul_le_mul_right _ (by omega : c ≤ c'))
  refine ⟨n + 1, ?_, hreg ▸ hex'⟩
  have hpow : 2 ^ (c * (k + 1)) ≤ 2 ^ (max c 2 * (k + 1)) :=
    Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_right _ (le_max_left c 2))
  have h2 : 2 ^ (max c 2 * (k + 1)) + 1 ≤ 2 ^ (c' * (k + 1)) := by
    have heq : c' * (k + 1) = max c 2 * (k + 1) + (k + 1) := by ring
    have hpos : 2 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right two_pos (Nat.succ_pos k)
    rw [heq, pow_add]
    nlinarith [Nat.two_pow_pos (max c 2 * (k + 1))]
  omega

/-! ## Adaptive and non-adaptive lookup-table friendliness -/

/-- `g` is adaptively `O_r(1)`-reducible at width multiplier `a` (`max (a * L) w₀ ≤ w`) to one
fixed finite family `ops : Fin q → BitOp` of compatible operations, independent of `r`. -/
@[expose] def FriendlyAt (a : ℕ) (g : BitOp) : Prop :=
  ∃ (q : ℕ) (ops : Fin q → BitOp), (∀ i, LookupTableCompatible (ops i)) ∧
    ∀ r, 1 ≤ r →
      ∃ (s T w₀ nReg : ℕ) (srcL srcX dst : Fin nReg)
        (code : Code (extendBitOps .standard ops (fun _ => none)) nReg),
        srcL ≠ srcX ∧ IsRegOnlyCode code ∧ ¬code.ReadsWidth ∧
        ∀ L w (x : Fin (2 ^ L)) (d : Data nReg),
          max (a * L) w₀ ≤ w → d.Bounded w → d.regs srcL = L → d.regs srcX = x.val →
          ∃ y, ExecWithin w (capBitOps (L / r + s) code) d y T ∧ y.regs dst = g L x

/-- Adaptive `O_r(1)` reduction of `g` to one fixed finite family `ops : Fin q → BitOp` of
compatible operations, independent of the split parameter `r` (`1 ≤ a` existential multiplier
with word-width guard `max (a * L) w₀ ≤ w`). -/
@[expose] def LookupTableFriendly (g : BitOp) : Prop :=
  ∃ a, 1 ≤ a ∧ FriendlyAt a g

/-- Width-1 specialization of `FriendlyAt` (`a = 1`), permitting exact full-word width `L = w`. -/
abbrev FullWordFriendly (g : BitOp) : Prop :=
  FriendlyAt 1 g

/-- Every width-1 `FullWordFriendly` operation is `LookupTableFriendly`. -/
theorem FullWordFriendly.toLookupTableFriendly {g : BitOp} (h : FullWordFriendly g) :
    LookupTableFriendly g :=
  ⟨1, le_rfl, h⟩

/-- 1-round parallel subclass of `LookupTableFriendly` (`qAns` injective and disjoint from `qK`
and `qX`). -/
@[expose] def NonAdaptiveFriendly (g : BitOp) : Prop :=
  ∃ (a q : ℕ) (ops : Fin q → BitOp), 1 ≤ a ∧ (∀ i, LookupTableCompatible (ops i)) ∧
    ∀ r, 1 ≤ r →
      ∃ (m s T₁ T₂ w₀ nReg : ℕ) (which : Fin m → Fin q)
        (srcL srcX dst : Fin nReg) (qK qX qAns : Fin m → Fin nReg)
        (splitCode combineCode : Code .standard nReg),
        srcL ≠ srcX ∧ Function.Injective qAns ∧
        (∀ j₁ j₂, qAns j₁ ≠ qK j₂ ∧ qAns j₁ ≠ qX j₂) ∧
        IsRegOnlyCode splitCode ∧ ¬splitCode.ReadsWidth ∧
        IsRegOnlyCode combineCode ∧ ¬combineCode.ReadsWidth ∧
        ∀ L w (x : Fin (2 ^ L)) (d : Data nReg),
          max (a * L) w₀ ≤ w → d.Bounded w → d.regs srcL = L → d.regs srcX = x.val →
          ∃ y₁, ExecWithin w splitCode d y₁ T₁ ∧
            (∀ j, ∃ _ : y₁.regs (qK j) ≤ L / r + s,
              ∃ hx : y₁.regs (qX j) < 2 ^ y₁.regs (qK j),
                Fits w (ops (which j) (y₁.regs (qK j)) ⟨y₁.regs (qX j), hx⟩)) ∧
            ∀ d₂ : Data nReg, d₂.mem = y₁.mem →
              (∀ i, (∀ j, qAns j ≠ i) → d₂.regs i = y₁.regs i) →
              (∀ j (hx : y₁.regs (qX j) < 2 ^ y₁.regs (qK j)),
                d₂.regs (qAns j) = ops (which j) (y₁.regs (qK j)) ⟨y₁.regs (qX j), hx⟩) →
              ∃ y₂, ExecWithin w combineCode d₂ y₂ T₂ ∧ y₂.regs dst = g L x

private def querySeq {q m nReg : ℕ} (ops : Fin q → BitOp) (which : Fin m → Fin q)
    (qK qX qAns : Fin m → Fin nReg) (kMax : ℕ) :
    (t : ℕ) → t ≤ m → Code (extendBitOps .standard ops (fun _ => some kMax)) nReg
  | 0, _ => .skip
  | t + 1, ht =>
    let j : Fin m := ⟨t, ht⟩
    .seq (querySeq ops which qK qX qAns kMax t (Nat.le_of_lt ht))
      (.op (.alu (.inr (which j)) (qAns j) ![qK j, qX j]))

private def querySeqUncapped {q m nReg : ℕ} (ops : Fin q → BitOp) (which : Fin m → Fin q)
    (qK qX qAns : Fin m → Fin nReg) :
    (t : ℕ) → t ≤ m → Code (extendBitOps .standard ops (fun _ => none)) nReg
  | 0, _ => .skip
  | t + 1, ht =>
    let j : Fin m := ⟨t, ht⟩
    .seq (querySeqUncapped ops which qK qX qAns t (Nat.le_of_lt ht))
      (.op (.alu (.inr (which j)) (qAns j) ![qK j, qX j]))

private theorem cap_querySeq {q m nReg : ℕ} (ops : Fin q → BitOp) (which : Fin m → Fin q)
    (qK qX qAns : Fin m → Fin nReg) (kMax : ℕ) :
    ∀ t (ht : t ≤ m),
      capBitOps kMax (querySeqUncapped ops which qK qX qAns t ht) =
        querySeq ops which qK qX qAns kMax t ht
  | 0, _ => rfl
  | t + 1, ht => by
    simp only [querySeqUncapped, querySeq, capBitOps_seq,
      cap_querySeq ops which qK qX qAns kMax t (Nat.le_of_lt ht)]
    rfl

private theorem querySeq_reg_nw {q m nReg : ℕ} (ops : Fin q → BitOp) (which : Fin m → Fin q)
    (qK qX qAns : Fin m → Fin nReg) :
    ∀ t (ht : t ≤ m),
      IsRegOnlyCode (querySeqUncapped ops which qK qX qAns t ht) ∧
      ¬(querySeqUncapped ops which qK qX qAns t ht).ReadsWidth
  | 0, _ => ⟨trivial, id⟩
  | t + 1, ht => by
    obtain ⟨h1, h2⟩ := querySeq_reg_nw ops which qK qX qAns t (Nat.le_of_lt ht)
    refine ⟨⟨h1, trivial⟩, fun h => h.elim h2 id⟩

private theorem querySeq_exec {q m nReg L s r w : ℕ} (ops : Fin q → BitOp)
    (which : Fin m → Fin q) (qK qX qAns : Fin m → Fin nReg)
    (hinj : Function.Injective qAns)
    (hdisj : ∀ j₁ j₂, qAns j₁ ≠ qK j₂ ∧ qAns j₁ ≠ qX j₂)
    {y₁ : Data nReg}
    (hq : ∀ j, ∃ _ : y₁.regs (qK j) ≤ L / r + s,
      ∃ hx : y₁.regs (qX j) < 2 ^ y₁.regs (qK j),
        Fits w (ops (which j) (y₁.regs (qK j)) ⟨y₁.regs (qX j), hx⟩)) :
    ∀ t (ht : t ≤ m), ∃ d₂ : Data nReg,
      ExecWithin w (querySeq ops which qK qX qAns (L / r + s) t ht) y₁ d₂ t ∧
      d₂.mem = y₁.mem ∧
      (∀ i, (∀ j : Fin m, j.val < t → qAns j ≠ i) → d₂.regs i = y₁.regs i) ∧
      (∀ (j : Fin m) (_ : j.val < t) (hx : y₁.regs (qX j) < 2 ^ y₁.regs (qK j)),
        d₂.regs (qAns j) = ops (which j) (y₁.regs (qK j)) ⟨y₁.regs (qX j), hx⟩)
  | 0, _ => ⟨y₁, ⟨0, Nat.zero_le _, .skip⟩, rfl, fun _ _ => rfl,
      fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  | t + 1, ht => by
    obtain ⟨dprev, hprev, hmem, hrest, hvals⟩ :=
      querySeq_exec ops which qK qX qAns hinj hdisj hq t (Nat.le_of_lt ht)
    let j : Fin m := ⟨t, ht⟩
    obtain ⟨hcap, hxlt, hfit⟩ := hq j
    have hk_eq : dprev.regs (qK j) = y₁.regs (qK j) :=
      hrest (qK j) fun j' _ => (hdisj j' j).1
    have hx_eq : dprev.regs (qX j) = y₁.regs (qX j) :=
      hrest (qX j) fun j' _ => (hdisj j' j).2
    let v := ops (which j) (y₁.regs (qK j)) ⟨y₁.regs (qX j), hxlt⟩
    let dnext := dprev.set (qAns j) v
    have hfn : dprev.regs ∘ ![qK j, qX j] = ![y₁.regs (qK j), y₁.regs (qX j)] := by
      funext t
      fin_cases t <;> assumption
    have hinterp : (extendBitOps .standard ops (fun _ => some (L / r + s))).interp w
        (.inr (which j)) (dprev.regs ∘ ![qK j, qX j]) = some v :=
      (congrArg ((extendBitOps .standard ops (fun _ => some (L / r + s))).interp w
          (.inr (which j))) hfn).trans
        (extendBitOps_interp_inr_eq (fun _ hm => Option.some.inj hm ▸ hcap) hxlt)
    refine ⟨dnext, hprev.seq (ExecWithin.alu hinterp hfit), hmem,
      fun i hi => ?_, fun j' hj' hx' => ?_⟩
    · simp only [dnext, Data.set, Function.update_of_ne (hi j (Nat.lt_succ_self t)).symm]
      exact hrest i fun j₀ hj₀ => hi j₀ (Nat.lt_succ_of_lt hj₀)
    · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hj') with heq | hlt
      · obtain rfl : j' = j := Fin.ext heq
        simp [dnext, Data.set, v]
      · have hne : qAns j' ≠ qAns j := hinj.ne (Fin.ne_of_val_ne hlt.ne)
        simp only [dnext, Data.set, Function.update_of_ne hne]
        exact hvals j' hlt hx'

private theorem cap_mapOp_eq {q nReg : ℕ} (ops : Fin q → BitOp) (kMax : ℕ)
    (c : Code .standard nReg) :
    capBitOps kMax (c.mapOp (baseHomExtendBitOps .standard ops (fun _ => none))) =
      c.mapOp (baseHomExtendBitOps .standard ops (fun _ => some kMax)) := by
  dsimp only [capBitOps, Code.mapOp]
  refine code_map_comp_eq (fun o => ?_) c
  rcases o with o | _
  · cases o <;> rfl
  · rfl

private theorem isRegOnly_mapOp {B₁ B₂ : Basis} {r : ℕ} (h : B₁.Hom B₂) :
    ∀ c : Code B₁ r, IsRegOnlyCode c → IsRegOnlyCode (c.mapOp h)
  | .op o, ho => by cases o <;> exact ho
  | .skip, hc | .rand _ _, hc => hc
  | .seq c₁ c₂, ⟨h1, h2⟩ => ⟨isRegOnly_mapOp h c₁ h1, isRegOnly_mapOp h c₂ h2⟩
  | .branch _ c₁ c₂, ⟨h1, h2⟩ => ⟨isRegOnly_mapOp h c₁ h1, isRegOnly_mapOp h c₂ h2⟩
  | .loop _ c, hc | .loopUntil _ c, hc => isRegOnly_mapOp h c hc

/-- Every 1-round parallel `NonAdaptiveFriendly` function is `LookupTableFriendly`. -/
theorem NonAdaptiveFriendly.toLookupTableFriendly {g : BitOp} :
    NonAdaptiveFriendly g → LookupTableFriendly g := by
  rintro ⟨a, q, ops, ha, hops, hr⟩
  refine ⟨a, ha, q, ops, hops, fun r hr1 => ?_⟩
  obtain ⟨m, s, T₁, T₂, w₀, nReg, which, srcL, srcX, dst, qK, qX, qAns, splitCode, combineCode,
    hsrc, hinj, hdisjQ, hsReg, hsNW, hcReg, hcNW, hrun⟩ := hr r hr1
  let h0 := baseHomExtendBitOps .standard ops (fun _ => none)
  let code := Code.seq (splitCode.mapOp h0)
    (Code.seq (querySeqUncapped ops which qK qX qAns m le_rfl) (combineCode.mapOp h0))
  have hreg : IsRegOnlyCode code :=
    ⟨isRegOnly_mapOp h0 splitCode hsReg, (querySeq_reg_nw ops which qK qX qAns m le_rfl).1,
      isRegOnly_mapOp h0 combineCode hcReg⟩
  have hnw : ¬code.ReadsWidth := by
    intro h
    rcases h with h | h | h
    · exact hsNW (Code.readsWidth_of_mapOp h0 h)
    · exact (querySeq_reg_nw ops which qK qX qAns m le_rfl).2 h
    · exact hcNW (Code.readsWidth_of_mapOp h0 h)
  refine ⟨s, T₁ + m + T₂, w₀, nReg, srcL, srcX, dst, code, hsrc, hreg, hnw, ?_⟩
  intro L w x d hw hb hL hX
  obtain ⟨y₁, hy₁, hq, hcomb⟩ := hrun L w x d hw hb hL hX
  obtain ⟨d₂, hd₂, hmem, hkeep, hvals⟩ :=
    querySeq_exec ops which qK qX qAns hinj hdisjQ hq m le_rfl
  obtain ⟨y₂, hy₂, hdst⟩ := hcomb d₂ hmem (fun i hi => hkeep i fun j _ => hi j)
    (fun j hx => hvals j j.isLt hx)
  refine ⟨y₂, ?_, hdst⟩
  simp only [code, h0, capBitOps_seq, cap_mapOp_eq, cap_querySeq]
  exact ((hy₁.mapOp _).seq (hd₂.seq (hy₂.mapOp _))).mono (by omega)

end Cslib.WordRAM.FourRussians

end
