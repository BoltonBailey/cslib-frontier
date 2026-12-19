/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Realization.Absorb
import Mathlib.Tactic.FinCases

/-!
# Compositional live-register wiring for `WordEncoding`

Symbolic register-index wiring for `Realizes .exact` and `RealizesBounded .exact` certificates over
wide `WordEncoding` environments (such as parameter records). Instead of letting `realize` unroll a
wide environment's `WordEncoding.encode` into concrete `Fin` indices, callers compose `Wire` maps
with `Wire.id`, `Wire.comp`, `Wire.fst`, `Wire.snd`, `Wire.prod`, and `Wire.wordAt`, then apply
`Wire.realizes` / `Wire.realizesBounded`, pure-value, constant-bind, and branching combinators in
`O(1)` kernel time.

## Main definitions

* `Cslib.WordRAM.Realization.Wire`: a static register-index map witnessing that `fn : ε → δ`
  merely selects and rearranges encoded words of `ε`.
* `Wire.id`, `Wire.comp`, `Wire.fst`, `Wire.snd`, `Wire.prod`, `Wire.liftFst`, `Wire.liftSnd`,
  `Wire.projFst`, `Wire.projSnd`, `Wire.wordAt`: compositional combinators for building `Wire`
  witnesses without unfolding `WordEncoding.encode`.

## Main results

* `Wire.realizes`, `Wire.pureWire`, `Wire.pureUnit`, `Wire.pureConst`, `Wire.bindConst`,
  `Wire.appConst`, `Wire.addConst`, `Wire.pureAdd`, `Wire.pureSub`, `Wire.pureMulAdd`,
  `Wire.pureConstMulAdd`, `Wire.pureConstMulAddConst`, `Wire.branchEq`, `Wire.branchLt`,
  `Wire.branchLe`, `Wire.branchEqConst`:
  `Realizes .exact` wiring combinators.
* `Wire.realizesBounded`, `Wire.pureBounded`, `Wire.pureUnitBounded`, `Wire.pureNoneBounded`,
  `Wire.pureSomeBounded`, `Wire.bindGlueBounded`, `Wire.bindConstBounded`, `Wire.branchEqBounded`,
  `Wire.branchLtBounded`: `RealizesBounded .exact` wiring combinators.
-/

public section

namespace Cslib.WordRAM.Realization

open Cslib.DataStructure

/-- Static register-index wiring witnessing that `fn : ε → δ` selects words of `ε` without
performing any Word-RAM computation. -/
structure Wire {ε δ : Type} [WordEncoding ε] [WordEncoding δ] (fn : ε → δ) where
  /-- Source register index in `ε` supplying each encoded word of `δ`. -/
  ix : Fin (WordEncoding.width δ) → Fin (WordEncoding.width ε)
  /-- Every encoded word of `fn e` equals the selected word of `e`. -/
  encode_eq : ∀ e i, WordEncoding.encode (fn e) i = WordEncoding.encode e (ix i)

namespace Wire

variable {α β γ δ ε : Type}
variable [WordEncoding α] [WordEncoding β] [WordEncoding γ] [WordEncoding δ] [WordEncoding ε]

/-- Reading a wired `ℕ` register from `WordEncoding.encode e` recovers its value. -/
@[simp, scoped grind =]
theorem encode_word {a : ε → ℕ} (wa : Wire a) (e : ε) :
    WordEncoding.encode e (wa.ix 0) = a e :=
  (wa.encode_eq e 0).symm

/-- Identity wiring on any `WordEncoding` environment. -/
def id : Wire (fun e : ε => e) where
  ix := _root_.id
  encode_eq _ _ := rfl

/-- Composition of two static register wirings. -/
def comp {g : δ → γ} {f : ε → δ} (wg : Wire g) (wf : Wire f) : Wire (fun e => g (f e)) where
  ix := wf.ix ∘ wg.ix
  encode_eq e i := (wg.encode_eq (f e) i).trans (wf.encode_eq e (wg.ix i))

/-- Left projection wiring from a product environment. -/
def fst : Wire (Prod.fst : α × β → α) where
  ix := Fin.castAdd _
  encode_eq
    | ⟨_, _⟩, _ => by simp [WordEncoding.encode, Fin.appendEquiv]

/-- Right projection wiring from a product environment. -/
def snd : Wire (Prod.snd : α × β → β) where
  ix := Fin.natAdd _
  encode_eq
    | ⟨_, _⟩, _ => by simp [WordEncoding.encode, Fin.appendEquiv]

/-- Product pairing of two wirings out of the same environment. -/
def prod {f : ε → α} {g : ε → β} (wf : Wire f) (wg : Wire g) : Wire (fun e => (f e, g e)) where
  ix := Fin.addCases wf.ix wg.ix
  encode_eq e := Fin.addCases
    (fun i => by simp [WordEncoding.encode, Fin.appendEquiv, wf.encode_eq])
    (fun j => by simp [WordEncoding.encode, Fin.appendEquiv, wg.encode_eq])

/-- Lift a wiring on the left component of a product environment. -/
def liftFst {f : α → γ} (w : Wire f) : Wire (fun p : α × β => f p.1) :=
  w.comp fst

/-- Lift a wiring on the right component of a product environment. -/
def liftSnd {f : β → γ} (w : Wire f) : Wire (fun p : α × β => f p.2) :=
  w.comp snd

/-- Project the left component of a product-valued wiring. -/
def projFst {f : ε → α × β} (w : Wire f) : Wire (fun e => (f e).1) :=
  fst.comp w

/-- Project the right component of a product-valued wiring. -/
def projSnd {f : ε → α × β} (w : Wire f) : Wire (fun e => (f e).2) :=
  snd.comp w

private def unit : Wire (fun _ : ε => ()) where
  ix := Fin.elim0
  encode_eq _ i := i.elim0

/-- Project the `i`-th encoded word of a wired value as a wired `ℕ` register. -/
def wordAt {f : ε → δ} (w : Wire f) (i : Fin (WordEncoding.width δ)) :
    Wire (fun e => WordEncoding.encode (f e) i) where
  ix _ := w.ix i
  encode_eq e j := by
    fin_cases j
    exact w.encode_eq e i

/-! ### `Realizes .exact` combinators -/

/-- Pull a zero-local-work `Realizes .exact` certificate back along a `Wire`. -/
theorem realizes {fn : ε → δ} (w : Wire fn) {p : δ → Memory.Prog α}
    {safe : ℕ → δ → Memory.State → Prop}
    (h : Realizes .exact p WordEncoding.encode WordEncoding.encode safe (fun _ _ => 0)) :
    Realizes .exact (fun e => p (fn e)) WordEncoding.encode WordEncoding.encode
      (fun width e s => safe width (fn e) s) (fun _ _ => 0) :=
  h.reindex fn WordEncoding.encode w.ix w.encode_eq

/-- Zero-local-work `Realizes .exact` certificate for returning any wired value `pure (fn e)`. -/
theorem pureWire {fn : ε → α} (w : Wire fn) :
    Realizes .exact (fun e => (pure (fn e) : Memory.Prog α))
      WordEncoding.encode WordEncoding.encode (fun _ _ _ => True) (fun _ _ => 0) :=
  (Realizes.pure₀ WordEncoding.encode WordEncoding.encode fn (fun i v => v (w.ix i))
    (P := fun _ => True) (bound := fun v => Finset.univ.sup v) (fun _ _ => True) w.encode_eq
    (fun i => GlueComputable.proj (w.ix i) fun _ _ => Finset.le_sup (Finset.mem_univ _))
    (fun w _ hv _ _ => (Finset.sup_lt_iff (Nat.two_pow_pos w)).mpr fun j _ => hv j)).consequence
    (fun _ _ _ _ _ _ => ⟨trivial, trivial⟩) (fun _ _ => le_rfl)

/-- Zero-local-work certificate for `pure ()` in any `WordEncoding` environment. -/
theorem pureUnit :
    Realizes .exact (fun _ : ε => (pure () : Memory.Prog Unit))
      WordEncoding.encode WordEncoding.encode (fun _ _ _ => True) (fun _ _ => 0) :=
  (unit (ε := ε)).pureWire

private theorem pureGlue {g : ε → ℕ} (f bound : (Fin (WordEncoding.width ε) → ℕ) → ℕ)
    (P : (Fin (WordEncoding.width ε) → ℕ) → Prop) {safe : ℕ → ε → Prop}
    (hg : ∀ e, g e = f (WordEncoding.encode e)) (hc : GlueComputable .exact f P bound)
    (hP : ∀ w e, safe w e → P (WordEncoding.encode e))
    (hB : ∀ w e, (∀ i, Fits w (WordEncoding.encode e i)) → safe w e →
      Fits w (bound (WordEncoding.encode e))) :
    Realizes .exact (fun e => (pure (g e) : Memory.Prog ℕ))
      WordEncoding.encode WordEncoding.encode (fun w e _ => safe w e) (fun _ _ => 0) :=
  (Realizes.pure₀ WordEncoding.encode WordEncoding.encode g (fun _ v => f v) (P := P)
    (bound := bound) (fun w v => ∃ e, WordEncoding.encode e = v ∧ safe w e)
    (fun e _ => hg e) (fun _ => hc)
    (fun w _ hv _ ⟨e, he, hs⟩ => he ▸ hB w e (he ▸ hv) hs)).consequence
    (fun w e _ _ _ h => ⟨hP w e h, e, rfl, h⟩) (fun _ _ => le_rfl)

/-- Zero-local-work certificate for returning a compile-time constant `c : ℕ`. -/
theorem pureConst (c : ℕ) :
    Realizes .exact (fun _ : ε => (pure c : Memory.Prog ℕ))
      WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w c) (fun _ _ => 0) :=
  pureGlue (fun _ => c) (fun _ => c) (fun _ => True) (fun _ => rfl)
    (GlueComputable.const c fun _ _ => le_rfl) (fun _ _ _ => trivial) (fun _ _ _ h => h)

/-- Bind a compile-time constant `c : ℕ` into the continuation `q`. -/
theorem bindConst (c : ℕ) {q : ε × ℕ → Memory.Prog α} {safeQ : ℕ → ε × ℕ → Memory.State → Prop}
    (hQ : Realizes .exact q WordEncoding.encode WordEncoding.encode safeQ (fun _ _ => 0)) :
    Realizes .exact (fun e => (pure c : Memory.Prog ℕ).bind fun a => q (e, a))
      WordEncoding.encode WordEncoding.encode
      (fun w e s => Fits w c ∧ safeQ w (e, c) s) (fun _ _ => 0) :=
  (pureConst (ε := ε) c).bind₀_of_run hQ (fun _ _ => c) (fun _ s => s)
    (fun _ _ => rfl) (fun _ _ => rfl)

/-- Supply a compile-time constant second argument `c : ℕ` alongside a wired input `wf`. -/
theorem appConst {f : ε → δ} (wf : Wire f) (c : ℕ) {p : δ × ℕ → Memory.Prog α}
    {safe : ℕ → δ × ℕ → Memory.State → Prop}
    (h : Realizes .exact p WordEncoding.encode WordEncoding.encode safe (fun _ _ => 0)) :
    Realizes .exact (fun e => p (f e, c)) WordEncoding.encode WordEncoding.encode
      (fun w e s => Fits w c ∧ safe w (f e, c) s) (fun _ _ => 0) :=
  ((pureConst (ε := ε) c).bind₀ (((wf.comp fst).prod snd).realizes h)).consequence
    (fun _ _ _ _ _ h => h) (fun _ _ => le_rfl)

/-- Zero-local-work certificate for adding a compile-time constant `c : ℕ` to a wired register. -/
theorem addConst {a : ε → ℕ} (wa : Wire a) (c : ℕ) :
    Realizes .exact (fun e => (pure (a e + c) : Memory.Prog ℕ))
      WordEncoding.encode WordEncoding.encode (fun w e _ => Fits w (a e + c)) (fun _ _ => 0) :=
  pureGlue (fun v => v (wa.ix 0) + c) (fun v => v (wa.ix 0) + c)
    (fun _ => True) (fun _ => by grind)
    ((GlueComputable.proj _ fun _ _ => Nat.le_add_right _ _).add
      (GlueComputable.const c fun _ _ => Nat.le_add_left _ _) fun _ _ => le_rfl)
    (fun _ _ _ => trivial) (fun _ _ _ _ => by grind)

/-- Zero-local-work certificate for adding two wired `ℕ` registers. -/
theorem pureAdd {a b : ε → ℕ} (wa : Wire a) (wb : Wire b) :
    Realizes .exact (fun e => (pure (a e + b e) : Memory.Prog ℕ))
      WordEncoding.encode WordEncoding.encode (fun w e _ => Fits w (a e + b e)) (fun _ _ => 0) :=
  pureGlue (fun v => v (wa.ix 0) + v (wb.ix 0)) (fun v => v (wa.ix 0) + v (wb.ix 0))
    (fun _ => True) (fun _ => by grind)
    ((GlueComputable.proj (wa.ix 0) fun _ _ => Nat.le_add_right _ _).add
      (GlueComputable.proj (wb.ix 0) fun _ _ => Nat.le_add_left _ _) fun _ _ => le_rfl)
    (fun _ _ _ => trivial) (fun _ _ _ _ => by grind)

/-- Zero-local-work certificate for exact subtraction `a e - b e` of two wired `ℕ` registers. -/
theorem pureSub {a b : ε → ℕ} (wa : Wire a) (wb : Wire b) :
    Realizes .exact (fun e => (pure (a e - b e) : Memory.Prog ℕ))
      WordEncoding.encode WordEncoding.encode
      (fun w e _ => b e ≤ a e ∧ Fits w (a e)) (fun _ _ => 0) :=
  pureGlue (fun v => v (wa.ix 0) - v (wb.ix 0)) (fun v => v (wa.ix 0))
    (fun v => v (wb.ix 0) ≤ v (wa.ix 0)) (fun _ => by grind)
    (GlueComputable.sub (GlueComputable.proj (wa.ix 0) fun _ _ => le_rfl)
      (GlueComputable.proj (wb.ix 0) fun _ h => h) (fun _ h => h)
      (fun _ _ => Nat.sub_le _ _))
    (fun _ _ _ => by grind) (fun _ _ _ _ => by grind)

/-- Zero-local-work certificate for fused multiply-add `a e * b e + c e` on wired `ℕ` registers. -/
theorem pureMulAdd {a b c : ε → ℕ} (wa : Wire a) (wb : Wire b) (wc : Wire c) :
    Realizes .exact (fun e => (pure (a e * b e + c e) : Memory.Prog ℕ))
      WordEncoding.encode WordEncoding.encode
      (fun w e _ => Fits w (a e) ∧ Fits w (b e) ∧ Fits w (a e * b e + c e)) (fun _ _ => 0) :=
  pureGlue (fun v => v (wa.ix 0) * v (wb.ix 0) + v (wc.ix 0))
    (fun v => max (max (v (wa.ix 0)) (v (wb.ix 0))) (v (wa.ix 0) * v (wb.ix 0) + v (wc.ix 0)))
    (fun _ => True) (fun _ => by grind)
    ((GlueComputable.mul
      (GlueComputable.proj (wa.ix 0) fun _ _ => (le_max_left _ _).trans (le_max_left _ _))
      (GlueComputable.proj (wb.ix 0) fun _ _ => (le_max_right _ _).trans (le_max_left _ _))
      (fun _ _ => (Nat.le_add_right _ _).trans (le_max_right _ _))).add
      (GlueComputable.proj (wc.ix 0) fun _ _ => (Nat.le_add_left _ _).trans (le_max_right _ _))
      (fun _ _ => le_max_right _ _))
    (fun _ _ _ => trivial)
    (fun _ _ _ h => by
      simp only [encode_word]
      exact max_lt (max_lt h.1 h.2.1) h.2.2)

/-- Zero-local-work certificate for `c * a e + b e` with positive compile-time constant `c`. -/
theorem pureConstMulAdd (c : ℕ) (hc : 0 < c) {a b : ε → ℕ} (wa : Wire a) (wb : Wire b) :
    Realizes .exact (fun e => (pure (c * a e + b e) : Memory.Prog ℕ))
      WordEncoding.encode WordEncoding.encode (fun w e _ => Fits w (c * a e + b e))
      (fun _ _ => 0) :=
  pureGlue (fun v => c * v (wa.ix 0) + v (wb.ix 0)) (fun v => c * v (wa.ix 0) + v (wb.ix 0))
    (fun _ => True) (fun _ => by grind)
    (((GlueComputable.proj (wa.ix 0) fun _ _ =>
        (Nat.le_mul_of_pos_left _ hc).trans (Nat.le_add_right _ _)).comp
      (GlueComputable.const_mul c) (fun _ _ => trivial) (fun _ _ => Nat.le_add_right _ _)).add
      (GlueComputable.proj (wb.ix 0) fun _ _ => Nat.le_add_left _ _) (fun _ _ => le_rfl))
    (fun _ _ _ => trivial) (fun _ _ _ _ => by grind)

/-- Zero-local-work certificate for `c * a e + d` with compile-time constants `0 < c` and `d`. -/
theorem pureConstMulAddConst (c d : ℕ) (hc : 0 < c) {a : ε → ℕ} (wa : Wire a) :
    Realizes .exact (fun e => (pure (c * a e + d) : Memory.Prog ℕ))
      WordEncoding.encode WordEncoding.encode (fun w e _ => Fits w (c * a e + d))
      (fun _ _ => 0) :=
  pureGlue (fun v => c * v (wa.ix 0) + d) (fun v => c * v (wa.ix 0) + d)
    (fun _ => True) (fun _ => by grind)
    (((GlueComputable.proj (wa.ix 0) fun _ _ =>
        (Nat.le_mul_of_pos_left _ hc).trans (Nat.le_add_right _ _)).comp
      (GlueComputable.const_mul c) (fun _ _ => trivial) (fun _ _ => Nat.le_add_right _ _)).add
      (GlueComputable.const d fun _ _ => Nat.le_add_left _ _) (fun _ _ => le_rfl))
    (fun _ _ _ => trivial) (fun _ _ _ _ => by grind)

private theorem branch {a b : ε → ℕ} (wa : Wire a) (wb : Wire b)
    (c : Cond (WordEncoding.width ε)) (rel : ℕ → ℕ → Prop) [∀ x y, Decidable (rel x y)]
    (hc : ∀ v, test c v ↔ rel (v (wa.ix 0)) (v (wb.ix 0)))
    {pos neg : ε → Memory.Prog α} {safePos safeNeg : ℕ → ε → Memory.State → Prop}
    (hp : Realizes .exact pos WordEncoding.encode WordEncoding.encode safePos (fun _ _ => 0))
    (hn : Realizes .exact neg WordEncoding.encode WordEncoding.encode safeNeg (fun _ _ => 0)) :
    Realizes .exact (fun e => if rel (a e) (b e) then pos e else neg e)
      WordEncoding.encode WordEncoding.encode
      (fun w e s => if rel (a e) (b e) then safePos w e s else safeNeg w e s) (fun _ _ => 0) := by
  have htest (e : ε) : test c (WordEncoding.encode e) ↔ rel (a e) (b e) := by
    grind
  exact ((Realizes.branch₀ c hp hn).congr (fun e => by simp only [htest e])).consequence
    (fun _ e _ _ _ h => by simpa only [htest e] using h) (fun _ _ => le_rfl)

/-- Branch on equality `a e = b e` between two wired `ℕ` registers. -/
theorem branchEq {a b : ε → ℕ} (wa : Wire a) (wb : Wire b)
    {pos neg : ε → Memory.Prog α} {safePos safeNeg : ℕ → ε → Memory.State → Prop}
    (hp : Realizes .exact pos WordEncoding.encode WordEncoding.encode safePos (fun _ _ => 0))
    (hn : Realizes .exact neg WordEncoding.encode WordEncoding.encode safeNeg (fun _ _ => 0)) :
    Realizes .exact (fun e => if a e = b e then pos e else neg e)
      WordEncoding.encode WordEncoding.encode
      (fun w e s => if a e = b e then safePos w e s else safeNeg w e s) (fun _ _ => 0) :=
  branch wa wb (.eq (wa.ix 0) (wb.ix 0)) Eq (fun _ => Iff.rfl) hp hn

/-- Branch on strict inequality `a e < b e` between two wired `ℕ` registers. -/
theorem branchLt {a b : ε → ℕ} (wa : Wire a) (wb : Wire b)
    {pos neg : ε → Memory.Prog α} {safePos safeNeg : ℕ → ε → Memory.State → Prop}
    (hp : Realizes .exact pos WordEncoding.encode WordEncoding.encode safePos (fun _ _ => 0))
    (hn : Realizes .exact neg WordEncoding.encode WordEncoding.encode safeNeg (fun _ _ => 0)) :
    Realizes .exact (fun e => if a e < b e then pos e else neg e)
      WordEncoding.encode WordEncoding.encode
      (fun w e s => if a e < b e then safePos w e s else safeNeg w e s) (fun _ _ => 0) :=
  branch wa wb (.lt (wa.ix 0) (wb.ix 0)) LT.lt (fun _ => Iff.rfl) hp hn

/-- Branch on non-strict inequality `a e ≤ b e` between two wired `ℕ` registers. -/
theorem branchLe {a b : ε → ℕ} (wa : Wire a) (wb : Wire b)
    {pos neg : ε → Memory.Prog α} {safePos safeNeg : ℕ → ε → Memory.State → Prop}
    (hp : Realizes .exact pos WordEncoding.encode WordEncoding.encode safePos (fun _ _ => 0))
    (hn : Realizes .exact neg WordEncoding.encode WordEncoding.encode safeNeg (fun _ _ => 0)) :
    Realizes .exact (fun e => if a e ≤ b e then pos e else neg e)
      WordEncoding.encode WordEncoding.encode
      (fun w e s => if a e ≤ b e then safePos w e s else safeNeg w e s) (fun _ _ => 0) :=
  ((branchLt wb wa hn hp).congr fun e => by simp only [← Nat.not_le, ite_not]).consequence
    (fun _ e _ _ _ h => by simpa only [← Nat.not_le, ite_not] using h) (fun _ _ => le_rfl)

/-- Branch on equality `a e = c` between a wired `ℕ` register and a compile-time constant `c`. -/
theorem branchEqConst {a : ε → ℕ} (wa : Wire a) (c : ℕ)
    {pos neg : ε → Memory.Prog α} {safePos safeNeg : ℕ → ε → Memory.State → Prop}
    (hp : Realizes .exact pos WordEncoding.encode WordEncoding.encode safePos (fun _ _ => 0))
    (hn : Realizes .exact neg WordEncoding.encode WordEncoding.encode safeNeg (fun _ _ => 0)) :
    Realizes .exact (fun e => if a e = c then pos e else neg e)
      WordEncoding.encode WordEncoding.encode
      (fun w e s => Fits w c ∧ if a e = c then safePos w e s else safeNeg w e s) (fun _ _ => 0) :=
  ((pureConst (ε := ε) c).bind₀
    (branchEq (wa.comp fst) snd (fst.realizes hp) (fst.realizes hn))).consequence
    (fun _ _ _ _ _ h => h) (fun _ _ => le_rfl)

/-! ### `RealizesBounded .exact` combinators -/

/-- Pull a zero-local-work `RealizesBounded .exact` certificate back along a `Wire`. -/
theorem realizesBounded {fn : ε → δ} (w : Wire fn) {p : δ → Memory.Prog α}
    {safe : ℕ → δ → Memory.State → Prop}
    (h : RealizesBounded .exact p WordEncoding.encode WordEncoding.encode safe (fun _ _ => 0)) :
    RealizesBounded .exact (fun e => p (fn e)) WordEncoding.encode WordEncoding.encode
      (fun width e s => safe width (fn e) s) (fun _ _ => 0) :=
  h.reindex fn WordEncoding.encode w.ix w.encode_eq

/-- Zero-local-work `RealizesBounded .exact` certificate for returning any wired value `fn e`. -/
theorem pureBounded {fn : ε → α} (w : Wire fn) :
    RealizesBounded .exact (fun e => (pure (fn e) : Memory.Prog α))
      WordEncoding.encode WordEncoding.encode (fun _ _ _ => True) (fun _ _ => 0) :=
  (RealizesBounded.pure₀ WordEncoding.encode WordEncoding.encode fn (fun i v => v (w.ix i))
    (P := fun _ => True) (bound := fun v => Finset.univ.sup v) (fun _ _ => True) w.encode_eq
    (fun i => GlueComputable.proj (w.ix i) fun _ _ => Finset.le_sup (Finset.mem_univ _))
    (fun w _ hv _ _ => (Finset.sup_lt_iff (Nat.two_pow_pos w)).mpr fun j _ => hv j)).consequence
    (fun _ _ _ _ _ _ => ⟨trivial, trivial⟩) (fun _ _ => le_rfl)

/-- Zero-local-work `RealizesBounded .exact` certificate for `pure ()`. -/
theorem pureUnitBounded :
    RealizesBounded .exact (fun _ : ε => (pure () : Memory.Prog Unit))
      WordEncoding.encode WordEncoding.encode (fun _ _ _ => True) (fun _ _ => 0) :=
  (unit (ε := ε)).pureBounded

/-- Zero-local-work `RealizesBounded .exact` certificate for `pure (none : Option ℕ)`. -/
theorem pureNoneBounded :
    RealizesBounded .exact (fun _ : ε => (pure none : Memory.Prog (Option ℕ)))
      WordEncoding.encode WordEncoding.encode (fun _ _ _ => True) (fun _ _ => 0) :=
  (RealizesBounded.pure₀ WordEncoding.encode WordEncoding.encode (fun _ => (none : Option ℕ))
    (fun _ _ => 0) (P := fun _ => True) (bound := fun _ => 0) (fun _ _ => True)
    (fun _ i => by fin_cases i <;> rfl) (fun _ => GlueComputable.const 0 fun _ _ => le_rfl)
    (fun w _ _ _ _ => Nat.two_pow_pos w)).consequence
    (fun _ _ _ _ _ _ => ⟨trivial, trivial⟩) (fun _ _ => le_rfl)

/-- Zero-local-work `RealizesBounded .exact` certificate for `pure (some (f e))`. -/
theorem pureSomeBounded {f : ε → ℕ} (w : Wire f) :
    RealizesBounded .exact (fun e => (pure (some (f e)) : Memory.Prog (Option ℕ)))
      WordEncoding.encode WordEncoding.encode (fun width _ _ => Fits width 1) (fun _ _ => 0) :=
  (RealizesBounded.pure₀ WordEncoding.encode WordEncoding.encode (fun e => some (f e))
    (fun i v => if i = 0 then 1 else v (w.ix 0)) (P := fun _ => True)
    (bound := fun v => max 1 (v (w.ix 0))) (fun width _ => Fits width 1)
    (fun e i => by
      fin_cases i
      · rfl
      · exact w.encode_eq e 0)
    (fun i => by
      fin_cases i
      · exact GlueComputable.const 1 fun _ _ => le_max_left _ _
      · exact GlueComputable.proj (w.ix 0) fun _ _ => le_max_right _ _)
    (fun _ _ hw _ h1 => max_lt h1 (hw (w.ix 0)))).consequence
    (fun _ _ _ _ _ h => ⟨trivial, h⟩) (fun _ _ => le_rfl)

/-- Bind a pure `GlueComputable` expression over a wired sub-environment into a `RealizesBounded`
continuation `q`. -/
theorem bindGlueBounded {proj : ε → δ} (w : Wire proj) {f : δ → β}
    {g : Fin (WordEncoding.width β) → (Fin (WordEncoding.width δ) → ℕ) → ℕ}
    {P : (Fin (WordEncoding.width δ) → ℕ) → Prop} {bound : (Fin (WordEncoding.width δ) → ℕ) → ℕ}
    {need : ℕ → (Fin (WordEncoding.width δ) → ℕ) → Prop}
    (hf : ∀ d i, WordEncoding.encode (f d) i = g i (WordEncoding.encode d))
    (hg : ∀ i, GlueComputable .exact (g i) P bound)
    (hneed : ∀ width v, (∀ i, Fits width (v i)) → P v → need width v → Fits width (bound v))
    {q : ε × β → Memory.Prog α} {safeQ : ℕ → ε × β → Memory.State → Prop}
    (hQ : RealizesBounded .exact q WordEncoding.encode WordEncoding.encode safeQ (fun _ _ => 0)) :
    RealizesBounded .exact (fun e => q (e, f (proj e))) WordEncoding.encode WordEncoding.encode
      (fun width e s => (P (WordEncoding.encode (proj e)) ∧
        need width (WordEncoding.encode (proj e))) ∧ safeQ width (e, f (proj e)) s)
      (fun _ _ => 0) :=
  ((w.realizesBounded (RealizesBounded.pure₀ WordEncoding.encode WordEncoding.encode f g need
      hf hg hneed)).bind₀_of_run hQ (fun e _ => f (proj e)) (fun _ s => s)
    (fun _ _ => rfl) (fun _ _ => rfl)).congr fun _ => rfl

/-- Bind a compile-time constant `c : ℕ` into a `RealizesBounded` continuation `q`. -/
theorem bindConstBounded (c : ℕ) {q : ε × ℕ → Memory.Prog α}
    {safeQ : ℕ → ε × ℕ → Memory.State → Prop}
    (hQ : RealizesBounded .exact q WordEncoding.encode WordEncoding.encode safeQ (fun _ _ => 0)) :
    RealizesBounded .exact (fun e => q (e, c)) WordEncoding.encode WordEncoding.encode
      (fun w e s => Fits w c ∧ safeQ w (e, c) s) (fun _ _ => 0) :=
  (bindGlueBounded (unit (ε := ε)) (f := fun _ => c)
    (g := fun _ _ => c) (P := fun _ => True) (bound := fun _ => c) (need := fun w _ => Fits w c)
    (fun _ _ => rfl) (fun _ => GlueComputable.const c fun _ _ => le_rfl)
    (fun _ _ _ _ h => h) hQ).consequence (fun _ _ _ _ _ ⟨h1, h2⟩ => ⟨⟨trivial, h1⟩, h2⟩)
    (fun _ _ => le_rfl)

private theorem branchBounded {P : ε → Prop} [DecidablePred P] (c : Cond (WordEncoding.width ε))
    (hc : ∀ e, test c (WordEncoding.encode e) ↔ P e)
    {pos neg : ε → Memory.Prog α} {safePos safeNeg : ℕ → ε → Memory.State → Prop}
    (hp : RealizesBounded .exact pos WordEncoding.encode WordEncoding.encode safePos (fun _ _ => 0))
    (hn : RealizesBounded .exact neg WordEncoding.encode WordEncoding.encode
      safeNeg (fun _ _ => 0)) :
    RealizesBounded .exact (fun e => if P e then pos e else neg e)
      WordEncoding.encode WordEncoding.encode
      (fun w e s => if P e then safePos w e s else safeNeg w e s) (fun _ _ => 0) :=
  ((RealizesBounded.branch₀ c hp hn).congr fun e => by simp only [hc]).consequence
    (fun _ _ _ _ _ h => by simpa only [hc] using h) (fun _ _ => le_rfl)

/-- Branch on equality `a e = b e` between two wired `ℕ` registers for `RealizesBounded`. -/
theorem branchEqBounded {a b : ε → ℕ} (wa : Wire a) (wb : Wire b)
    {pos neg : ε → Memory.Prog α} {safePos safeNeg : ℕ → ε → Memory.State → Prop}
    (hp : RealizesBounded .exact pos WordEncoding.encode WordEncoding.encode safePos (fun _ _ => 0))
    (hn : RealizesBounded .exact neg WordEncoding.encode WordEncoding.encode
      safeNeg (fun _ _ => 0)) :
    RealizesBounded .exact (fun e => if a e = b e then pos e else neg e)
      WordEncoding.encode WordEncoding.encode
      (fun w e s => if a e = b e then safePos w e s else safeNeg w e s) (fun _ _ => 0) :=
  branchBounded (.eq (wa.ix 0) (wb.ix 0))
    (fun e => by simp [test, Cond.Holds]) hp hn

/-- Branch on strict inequality `a e < b e` between two wired `ℕ` registers for
`RealizesBounded`. -/
theorem branchLtBounded {a b : ε → ℕ} (wa : Wire a) (wb : Wire b)
    {pos neg : ε → Memory.Prog α} {safePos safeNeg : ℕ → ε → Memory.State → Prop}
    (hp : RealizesBounded .exact pos WordEncoding.encode WordEncoding.encode safePos (fun _ _ => 0))
    (hn : RealizesBounded .exact neg WordEncoding.encode WordEncoding.encode
      safeNeg (fun _ _ => 0)) :
    RealizesBounded .exact (fun e => if a e < b e then pos e else neg e)
      WordEncoding.encode WordEncoding.encode
      (fun w e s => if a e < b e then safePos w e s else safeNeg w e s) (fun _ _ => 0) :=
  branchBounded (.lt (wa.ix 0) (wb.ix 0))
    (fun e => by simp [test, Cond.Holds]) hp hn

end Wire

end Cslib.WordRAM.Realization
