/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module

-- upstream: candidate
public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.FourRussians.Lowering
public import CslibFrontier.Computability.WordRAM.Function
import CslibFrontier.Computability.WordRAM.FourRussians.BankLowering
import CslibFrontier.Computability.WordRAM.InputArray
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Probability.PMF.Map

/-!
# Whole-Algorithm Four-Russians Reduction on the Standard Word RAM

Compiles arbitrary structured, flat, and randomized algorithms over a `MixedOpFamily` into single
fixed standard Word-RAM programs (`Code .standard`, `Program .standard`) using Layout B
(`tabBase = M`, unshifted caller `[0, M)`), within `O(2^((c+1)*Lc) + 2^(ε*Lf))` extra words and
build instructions (constants depending on the family and `ε`).

## Main definitions

* `Cslib.WordRAM.FourRussians.projMixed`, `Cslib.WordRAM.FourRussians.clipData`: Layout-B
  projection and memory clipping above `M`.
* `Cslib.WordRAM.FourRussians.liftParamsReg`: embedding of `r + 4` parameter-setup registers into
  compiled Layout-B register files.

## Main results

* `Cslib.WordRAM.FourRussians.elimMixed_execBounded_of_lowering`,
  `Cslib.WordRAM.FourRussians.elimMixed_execBounded`,
  `Cslib.WordRAM.FourRussians.elimMixed_execRandBounded`,
  `Cslib.WordRAM.FourRussians.elimMixed_execCodeDist_of_lowering`,
  `Cslib.WordRAM.FourRussians.elimMixed_execCodeDist`: `n`-free deterministic, randomized, and
  distributional Layout-B reductions over `MixedOpFamily`.
* `Cslib.WordRAM.FourRussians.liftParamsReg_width_post`,
  `Cslib.WordRAM.FourRussians.paramsPrefix_init_execWithin`,
  `Cslib.WordRAM.FourRussians.elimMixed_computesInTime`,
  `Cslib.WordRAM.FourRussians.elimMixed_uniformComputableInTime`,
  `Cslib.WordRAM.FourRussians.elimMixed_uniformDecidableInTime`,
  `Cslib.WordRAM.FourRussians.elimMixed_program_halts`: flat `Program`, decision, and randomized
  halting lowering endpoints.
-/

public section

namespace Cslib.WordRAM.FourRussians

open Cslib.WordRAM
open Cslib.DataStructure Cslib.Probability
open scoped ENNReal

attribute [local grind =] Data.set_regs_of_eq Data.set_regs_of_ne
  Data.write_mem_of_eq Data.write_mem_of_ne

/-! ## §1. Layout-B Embedding & Mixed-Step Bridge -/

/-- Project lowered Layout-B data back to caller registers `0..r-1` and `[0, M)` memory. -/
@[expose] def projMixed {r rAux : ℕ} (M : ℕ) (z : Data (r + (4 + rAux))) : Data r where
  regs i := z.regs (Fin.castAdd (4 + rAux) i)
  mem a := if a < M then z.mem a else 0

/-- `projMixed` reads caller register `i` via `Fin.castAdd`. -/
@[scoped grind =]
theorem projMixed_regs {r rAux : ℕ} (M : ℕ) (z : Data (r + (4 + rAux))) (i : Fin r) :
    (projMixed M z).regs i = z.regs (Fin.castAdd (4 + rAux) i) := rfl

/-- `projMixed` preserves memory below `M` and zeroes addresses at or above `M`. -/
@[scoped grind =]
theorem projMixed_mem {r rAux : ℕ} (M : ℕ) (z : Data (r + (4 + rAux))) (a : ℕ) :
    (projMixed M z).mem a = if a < M then z.mem a else 0 := rfl

/-- Zero caller memory at all addresses `M` and above. -/
@[expose] def clipData {r : ℕ} (M : ℕ) (x : Data r) : Data r where
  regs := x.regs
  mem a := if a < M then x.mem a else 0

/-- `clipData` preserves all registers. -/
@[scoped grind =]
theorem clipData_regs {r : ℕ} (M : ℕ) (x : Data r) : (clipData M x).regs = x.regs := rfl

/-- `clipData` preserves memory below `M` and zeroes addresses at or above `M`. -/
@[scoped grind =]
theorem clipData_mem {r : ℕ} (M : ℕ) (x : Data r) (a : ℕ) :
    (clipData M x).mem a = if a < M then x.mem a else 0 := rfl

@[local grind =]
private theorem clipData_set {r M : ℕ} (x : Data r) (i : Fin r) (v : ℕ) :
    clipData M (x.set i v) = (clipData M x).set i v := rfl

private theorem clipData_cond {r M : ℕ} (t : Cond r) (x : Data r) :
    t.Holds (clipData M x) ↔ t.Holds x := by
  cases t <;> rfl

private theorem clipData_op_eval {B : Basis} {r w M : ℕ} {o : Op B r} {x y : Data r}
    (hb : o.BoundedAccess M x) (ho : o.eval w x = some y) :
    o.eval w (clipData M x) = some (clipData M y) := by
  cases o with
  | const d v =>
    simp only [Op.eval, Data.put, Option.ite_none_right_eq_some, Option.some.injEq] at ho ⊢
    exact ⟨ho.1, ho.2 ▸ (clipData_set x d v).symm⟩
  | copy d s =>
    obtain rfl := Option.some.inj ho
    exact congrArg some (clipData_set x d (x.regs s)).symm
  | alu f d args =>
    obtain ⟨v, hv, hf, rfl⟩ := Op.eval_alu_eq_some.mp ho
    exact Op.eval_alu_eq_some.mpr ⟨v, hv, hf, rfl⟩
  | load d a =>
    have ha : x.regs a < M := hb
    obtain rfl := Option.some.inj ho
    exact congrArg some (Data.ext (funext fun i => by grind) (funext fun b => by grind))
  | store a s =>
    have ha : x.regs a < M := hb
    obtain rfl := Option.some.inj ho
    exact congrArg some (Data.ext rfl (funext fun b => by grind))

private theorem clipData_evalBounded {B : Basis} {r w M : ℕ} {o : Op B r} {a b : Data r}
    (he : (boundedInstructionSet w M B r).eval (Sum.inl o) a = some b) :
    (boundedInstructionSet w M B r).eval (Sum.inl o) (clipData M a) = some (clipData M b) := by
  obtain ⟨hb, hy⟩ := boundedInstructionSet_eval_eq_some.mp he
  exact boundedInstructionSet_eval_eq_some.mpr ⟨by cases o <;> exact hb, clipData_op_eval hb hy⟩

private theorem execBoundedExact_clipMem {B : Basis} {r w M n : ℕ} {c : Code B r}
    {x y : Data r} (he : ExecBoundedExact w M c x y n) :
    ExecBoundedExact w M c (clipData M x) (clipData M y) n := by
  simpa only [Cslib.Program.Code.map_id] using
    Cslib.Program.Exec.map (I := boundedInstructionSet w M B r)
    (J := boundedInstructionSet w M B r) (op := id) (test := id) (state := clipData M)
    (fun o a b h => match o with
      | .inl _ => clipData_evalBounded h
      | .inr _ => by simp only [boundedInstructionSet, reduceCtorEq] at h)
    (fun _ _ => clipData_cond _ _) he

private theorem execBounded_clipMem {B : Basis} {r w M T : ℕ} {c : Code B r} {x y : Data r}
    (h : ExecBounded w M c x y T) :
    ExecBounded w M c (clipData M x) (clipData M y) T := by
  rcases h with ⟨n, hn, he⟩
  exact ⟨n, hn, execBoundedExact_clipMem he⟩

private theorem execRandBounded_clipMem {B : Basis} {r w M : ℕ} {c : Code B r} {x : Data r}
    {m : ProbComp (Data r × ℕ)} (h : ExecRandBounded w M c x m) :
    ExecRandBounded w M c (clipData M x)
      ((fun z : Data r × ℕ => (clipData M z.1, z.2)) <$> m) := by
  have ops (o : GenericOp B r) (a : Data r) (dist : ProbComp (Data r))
      (he : evalBoundedRandOp w M o a = some dist) :
      evalBoundedRandOp w M o (clipData M a) = some (clipData M <$> dist) := by
    rcases o with o | draw
    · obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp he
      simp only [evalBoundedRandOp, map_pure]
      exact congrArg (Option.map pure) (clipData_evalBounded hy)
    · rcases draw with ⟨dst, src⟩
      dsimp only [evalBoundedRandOp, evalGenericOp] at he ⊢
      have hf : Fits w (a.regs src) := by
        split_ifs at he with hf
        exact hf
      simp only [clipData, hf, ↓reduceIte, Option.some.injEq] at he ⊢
      subst dist
      rfl
  simpa only [Cslib.Program.Code.map_id] using
    Cslib.Program.ExecRand.map (I := boundedInstructionSet w M B r)
    (J := boundedInstructionSet w M B r) (op := id) (test := id)
    (state := clipData M) ops clipData_cond h

private def mixedEnvReg {r qTab mScr : ℕ} (u : Fin (4 * qTab + 1)) :
    Fin (r + (4 + ((4 * qTab + 1) + mScr))) :=
  Fin.natAdd r (Fin.natAdd 4 (Fin.castAdd mScr u))

private def mixedScrReg {r qTab mScr n : ℕ} (hn : n ≤ mScr) (j : Fin n) :
    Fin (r + (4 + ((4 * qTab + 1) + mScr))) :=
  Fin.natAdd r (Fin.natAdd 4 (Fin.natAdd (4 * qTab + 1) (Fin.castLE hn j)))

@[local grind =]
private theorem mixedEnvReg_val {r qTab mScr : ℕ} (u : Fin (4 * qTab + 1)) :
    (mixedEnvReg (r := r) (qTab := qTab) (mScr := mScr) u).val = r + 4 + u.val := by
  simp [mixedEnvReg, Nat.add_assoc]

@[local grind =]
private theorem mixedScrReg_val {r qTab mScr n : ℕ} (hn : n ≤ mScr) (j : Fin n) :
    (mixedScrReg (r := r) (qTab := qTab) hn j).val = r + 4 + (4 * qTab + 1) + j.val := by
  simp [mixedScrReg, Nat.add_assoc]

private theorem mixedEnvReg_inj {r qTab mScr : ℕ} :
    Function.Injective (mixedEnvReg (r := r) (qTab := qTab) (mScr := mScr)) :=
  fun _ _ h => Fin.ext (by grind [congrArg Fin.val h])

private theorem mixedScrReg_inj {r qTab mScr n : ℕ} (hn : n ≤ mScr) :
    Function.Injective (mixedScrReg (r := r) (qTab := qTab) hn) :=
  fun _ _ h => Fin.ext (by grind [congrArg Fin.val h])

private abbrev mixedArg0 {F : MixedOpFamily} {capC? capF? : Option ℕ}
    (i : Fin (F.qCompat + F.qFriendly)) :
    Fin ((F.toBasis .standard capC? capF?).Arity (.inr i)) :=
  ⟨0, Nat.zero_lt_two⟩

private abbrev mixedArg1 {F : MixedOpFamily} {capC? capF? : Option ℕ}
    (i : Fin (F.qCompat + F.qFriendly)) :
    Fin ((F.toBasis .standard capC? capF?).Arity (.inr i)) :=
  ⟨1, Nat.one_lt_two⟩

private def compileMixedOp {F : MixedOpFamily} {qTab nScr r : ℕ}
    {capC? capF? : Option ℕ} (mScr : ℕ) (hm : nScr ≤ mScr)
    (emitOp : ∀ {r' : ℕ}, (Fin (4 * qTab + 1) → Fin r') → Fin (F.qCompat + F.qFriendly) →
      Fin r' → Fin r' → Fin r' → (Fin nScr → Fin r') → Code .standard r') :
    Op (F.toBasis .standard capC? capF?) r →
      Code .standard (r + (4 + ((4 * qTab + 1) + mScr)))
  | .const d v => .op (.const (Fin.castAdd _ d) v)
  | .copy d s => .op (.copy (Fin.castAdd _ d) (Fin.castAdd _ s))
  | .load d a => .op (.load (Fin.castAdd _ d) (Fin.castAdd _ a))
  | .store a s => .op (.store (Fin.castAdd _ a) (Fin.castAdd _ s))
  | .alu (.inl f) d args =>
    .op (.alu f (Fin.castAdd _ d) fun i => Fin.castAdd _ (args i))
  | .alu (.inr i) d args =>
    .seq (emitOp mixedEnvReg i (Fin.castAdd _ (args (mixedArg0 i)))
        (Fin.castAdd _ (args (mixedArg1 i))) (Fin.castAdd _ d) (mixedScrReg hm))
      (clearRangeCode (r + 4 + (4 * qTab + 1)) nScr (by omega))

private theorem expand_compileMixedOp_capMixedCode {F : MixedOpFamily} {qTab nScr r Lc Lf : ℕ}
    (mScr : ℕ) (hm : nScr ≤ mScr)
    (emitOp : ∀ {r' : ℕ}, (Fin (4 * qTab + 1) → Fin r') → Fin (F.qCompat + F.qFriendly) →
      Fin r' → Fin r' → Fin r' → (Fin nScr → Fin r') → Code .standard r')
    (c : Code (F.toBasis .standard none none) r) :
    expandCode (compileMixedOp (capC? := some Lc) (capF? := some Lf) mScr hm emitOp)
        (Fin.castAdd (4 + ((4 * qTab + 1) + mScr))) (capMixedCode Lc Lf c) =
      expandCode (compileMixedOp (capC? := none) (capF? := none) mScr hm emitOp)
        (Fin.castAdd (4 + ((4 * qTab + 1) + mScr))) c := by
  induction c with
  | skip => rfl
  | op o =>
    cases o with
    | const _ _ | copy _ _ | load _ _ | store _ _ => rfl
    | alu f d args =>
      cases f with
      | inl g => rfl
      | inr i => rfl
  | rand _ _ => rfl
  | seq _ _ ih1 ih2 => exact congrArg₂ Code.seq ih1 ih2
  | branch _ _ _ ih1 ih2 => exact congrArg₂ (Code.branch _) ih1 ih2
  | loop _ _ ih => exact congrArg (Code.loop _) ih
  | loopUntil _ _ ih => exact congrArg (Code.loopUntil _) ih

private theorem compileMixed_not_readsWidth {F : MixedOpFamily} {qTab nScr r : ℕ}
    (mScr : ℕ) (hm : nScr ≤ mScr)
    (emitOp : ∀ {r' : ℕ}, (Fin (4 * qTab + 1) → Fin r') → Fin (F.qCompat + F.qFriendly) →
      Fin r' → Fin r' → Fin r' → (Fin nScr → Fin r') → Code .standard r')
    (hnw_emit : ∀ {r'} env i rk rx dst scr,
      ¬(emitOp (r' := r') env i rk rx dst scr).ReadsWidth)
    {c : Code (F.toBasis .standard none none) r} (hc : ¬c.ReadsWidth) :
    ¬(expandCode (compileMixedOp (capC? := none) (capF? := none) mScr hm emitOp)
        (Fin.castAdd (4 + ((4 * qTab + 1) + mScr))) c).ReadsWidth := by
  refine expandCode_not_readsWidth (fun o ho => ?_) hc
  cases o with
  | const _ _ | copy _ _ | load _ _ | store _ _ => exact id
  | alu f _ _ =>
    cases f with
    | inl _ => exact ho
    | inr _ =>
      intro h
      rcases h with h | h
      · exact hnw_emit _ _ _ _ _ _ h
      · exact clearRangeCode_not_readsWidth _ _ _ h

private def mixedExtra {qTab : ℕ} (B : BankSpec qTab) (mScr M Lc Lf w : ℕ) :
    Fin (4 + ((4 * qTab + 1) + mScr)) → ℕ :=
  Fin.append ![Lc, Lf, M, w] (Fin.append (B.bank M w Lc Lf).env (fun _ => 0))

private def mixedEmb {qTab r : ℕ} (B : BankSpec qTab) (mScr M Lc Lf w : ℕ)
    (tabMem : ℕ → ℕ) (x : Data r) : Data (r + (4 + ((4 * qTab + 1) + mScr))) :=
  { embedData (mixedExtra B mScr M Lc Lf w) x with
    mem := memInsert M (B.extraWords Lc Lf) tabMem x.mem }

private theorem mixedEmb_injective {qTab r : ℕ} (B : BankSpec qTab) (mScr M Lc Lf w : ℕ)
    (tabMem : ℕ → ℕ) :
    Function.Injective (mixedEmb (r := r) B mScr M Lc Lf w tabMem) := by
  intro x₁ x₂ h
  refine Data.ext (funext fun i => ?_) (memInsert_injective M (B.extraWords Lc Lf) tabMem ?_)
  · simpa only [mixedEmb, embedData_regs_castAdd] using
      congrArg (fun d => d.regs (Fin.castAdd (4 + ((4 * qTab + 1) + mScr)) i)) h
  · exact congrArg Data.mem h

@[local grind =]
private theorem mixedEmb_mem {qTab r : ℕ} (B : BankSpec qTab) (mScr M Lc Lf w : ℕ)
    (tabMem : ℕ → ℕ) (x : Data r) (a : ℕ) :
    (mixedEmb B mScr M Lc Lf w tabMem x).mem a =
      memInsert M (B.extraWords Lc Lf) tabMem x.mem a := rfl

@[local grind =]
private theorem mixedEmb_regs_caller {qTab r : ℕ} (B : BankSpec qTab) (mScr M Lc Lf w : ℕ)
    (tabMem : ℕ → ℕ) (x : Data r) (i : Fin r) :
    (mixedEmb B mScr M Lc Lf w tabMem x).regs (Fin.castAdd _ i) = x.regs i :=
  embedData_regs_castAdd (mixedExtra B mScr M Lc Lf w) x i

private theorem mixedEmb_set {qTab r : ℕ} (B : BankSpec qTab) (mScr M Lc Lf w : ℕ)
    (tabMem : ℕ → ℕ) (x : Data r) (i : Fin r) (v : ℕ) :
    mixedEmb B mScr M Lc Lf w tabMem (x.set i v) =
      (mixedEmb B mScr M Lc Lf w tabMem x).set (Fin.castAdd _ i) v := by
  have hs := congrArg Data.regs (embedData_set (mixedExtra B mScr M Lc Lf w) x i v)
  exact Data.ext hs rfl

private theorem mixedEmb_cond {qTab r : ℕ} (B : BankSpec qTab) (mScr M Lc Lf w : ℕ)
    (tabMem : ℕ → ℕ) (t : Cond r) (x : Data r) :
    (t.rename (Fin.castAdd _)).Holds (mixedEmb B mScr M Lc Lf w tabMem x) ↔ t.Holds x := by
  cases t <;> simp only [Cond.rename, Cond.Holds, mixedEmb_regs_caller]

private theorem projMixed_mixedEmb {qTab r : ℕ} (B : BankSpec qTab) (mScr M Lc Lf w : ℕ)
    (tabMem : ℕ → ℕ) (x : Data r) :
    projMixed M (mixedEmb B mScr M Lc Lf w tabMem x) = clipData M x :=
  Data.ext (funext fun i => by grind) (funext fun a => by grind)

/-- Machine data invariant: every register/memory cell fits in `w` bits and memory above `M`
is zeroed. -/
private def MixedInv {r : ℕ} (M w : ℕ) (x : Data r) : Prop :=
  x.Bounded w ∧ ∀ a, M ≤ a → x.mem a = 0

private theorem clipData_inv_of_d {r rAux w M : ℕ} {x : Data r} {d : Data (r + (4 + rAux))}
    (hd_bd : d.Bounded w) (hd_x : ∀ i : Fin r, d.regs (Fin.castAdd (4 + rAux) i) = x.regs i)
    (hd_mlt : ∀ a < M, d.mem a = x.mem a) : MixedInv M w (clipData M x) :=
  ⟨⟨fun i => hd_x i ▸ hd_bd.1 _, fun a => by
      have := hd_mlt a
      have := hd_bd.2 a
      grind [Fits, fits_zero]⟩, fun a ha => by grind⟩

private theorem mixedInv_set {M w r : ℕ} {x : Data r} (dst src : Fin r) {v : ℕ}
    (hx : MixedInv M w x) (hv : v ≤ x.regs src) : MixedInv M w (x.set dst v) :=
  ⟨⟨fun i => by
      have := hx.1.1 src
      have := hx.1.1 i
      grind [Fits], hx.1.2⟩, hx.2⟩

private theorem memInsert_tabMem_rep {qTab : ℕ} {B : BankSpec qTab} {M w Lc Lf : ℕ}
    {tabMem mem : ℕ → ℕ} (hrep : (B.bank M w Lc Lf).Rep tabMem) :
    (B.bank M w Lc Lf).Rep (memInsert M (B.extraWords Lc Lf) tabMem mem) := fun t k x hx => by
  have hlt := prefixIndex_lt (kMax := B.cap Lc Lf t) hx x.isLt
  have h := hrep t k x hx
  simp only [BankSpec.bank_layouts, StorageBackend.wordAligned_read] at h ⊢
  grind

private theorem mixedEmb_bounded {qTab r : ℕ} {B : BankSpec qTab} {mScr M Lc Lf w : ℕ}
    {tabMem : ℕ → ℕ} (hok : (B.bank M w Lc Lf).Ok w)
    (htab : ∀ a, M ≤ a → a < M + B.extraWords Lc Lf → Fits w (tabMem a))
    (hflc : Fits w Lc) (hflf : Fits w Lf) (hfm : Fits w M) (hfw : Fits w w)
    {x : Data r} (hx : x.Bounded w) :
    (mixedEmb B mScr M Lc Lf w tabMem x).Bounded w :=
  ⟨(embedData_bounded (Fin.addCases
      (fun i => by fin_cases i <;> simp only [mixedExtra, Fin.append_left] <;> assumption)
      (Fin.addCases (fun u => by simpa only [mixedExtra, Fin.append_right, Fin.append_left] using
          (B.bank M w Lc Lf).env_bounded hok u)
        fun _ => by simpa only [mixedExtra, Fin.append_right] using fits_zero w)) hx).1,
    fun a => by
      have := hx.2 a
      have := hx.2 (a - B.extraWords Lc Lf)
      have := htab a
      grind⟩

private theorem mixedScrReg_ne_castAdd {r qTab mScr n : ℕ} (hn : n ≤ mScr)
    (j : Fin n) (k : Fin r) : mixedScrReg (qTab := qTab) hn j ≠ Fin.castAdd _ k :=
  Fin.ne_of_val_ne (by grind)

private theorem mixedScrReg_ne_env {r qTab mScr n : ℕ} (hn : n ≤ mScr)
    (j : Fin n) (u : Fin (4 * qTab + 1)) :
    mixedScrReg (r := r) hn j ≠ mixedEnvReg u :=
  Fin.ne_of_val_ne (by grind)

private theorem mixedStep_alu_inr {F : MixedOpFamily} {ε : ℝ} {r w Lc Lf M : ℕ}
    (L : MixedLowering F StorageBackend.wordAligned ε)
    (mScr : ℕ) (hm : L.nScr ≤ mScr)
    (haw : max (L.aMax * Lf) L.w₀ ≤ w)
    (hok : ((mixedBankSpec L).bank M w Lc Lf).Ok w) (hflc : Fits w Lc) (hflf : Fits w Lf)
    (hfm : Fits w M) (hfw : Fits w w) {tabMem : ℕ → ℕ}
    (hrep : ((mixedBankSpec L).bank M w Lc Lf).Rep tabMem)
    (htab : ∀ a, M ≤ a → a < M + (mixedBankSpec L).extraWords Lc Lf → Fits w (tabMem a))
    (i : Fin (F.qCompat + F.qFriendly)) (d : Fin r)
    (args : Fin ((F.toBasis .standard (some Lc) (some Lf)).Arity (.inr i)) → Fin r)
    {x y : Data r} (hx : x.Bounded w)
    (ho : (Op.alu (.inr i) d args :
      Op (F.toBasis .standard (some Lc) (some Lf)) r).eval w x = some y) :
    ExecBounded w (M + (mixedBankSpec L).extraWords Lc Lf)
        (compileMixedOp (capC? := some Lc) (capF? := some Lf) mScr hm L.emitOp
          (.alu (.inr i) d args))
        (mixedEmb (mixedBankSpec L) mScr M Lc Lf w tabMem x)
        (mixedEmb (mixedBankSpec L) mScr M Lc Lf w tabMem y)
        (L.K + L.nScr) := by
  let B := mixedBankSpec L
  let emb := mixedEmb (r := r) B mScr M Lc Lf w tabMem
  rcases Option.bind_eq_some_iff.mp ho with ⟨v, hfv, hput⟩
  obtain ⟨_, rfl⟩ := Data.put_eq_some.mp hput
  have harg : ![((emb x).regs (Fin.castAdd _ (args (mixedArg0 i)))),
      ((emb x).regs (Fin.castAdd _ (args (mixedArg1 i))))] = x.regs ∘ args :=
    funext fun j => by fin_cases j <;> exact mixedEmb_regs_caller _ _ _ _ _ _ _ _ _
  obtain ⟨y1, hy1, hy1m, hy1d, hy1r⟩ := L.execBounded (B.bank M w Lc Lf) mixedEnvReg i
    (Fin.castAdd _ (args (mixedArg0 i))) (Fin.castAdd _ (args (mixedArg1 i)))
    (Fin.castAdd _ d) (mixedScrReg hm) (emb x) v rfl (funext fun t => (L.subCap_eq Lc Lf t).symm)
    hok (memInsert_tabMem_rep hrep) haw (mixedScrReg_inj hm)
    (fun j => ⟨mixedScrReg_ne_castAdd hm j _, mixedScrReg_ne_castAdd hm j _,
      mixedScrReg_ne_castAdd hm j _, mixedScrReg_ne_env hm j⟩)
    (mixedEmb_bounded hok htab hflc hflf hfm hfw hx)
    (funext fun u => by simp only [emb, mixedEmb, mixedExtra, mixedEnvReg, Function.comp_apply,
      embedData_regs_natAdd, Fin.append_right, Fin.append_left]) (harg ▸ hfv)
  obtain ⟨y2, hy2, hy2m, hy2p, hy2z⟩ :=
    clearRangeCode_execBounded (B := .standard) (w := w) (L := M + B.extraWords Lc Lf)
      (r + 4 + (4 * L.qTab + 1)) L.nScr (by omega) y1
  rw [← show y2 = mixedEmb (mixedBankSpec L) mScr M Lc Lf w tabMem (x.set d v) from
      Data.ext (funext fun reg => ?_) (hy2m.trans hy1m)]
  · exact (hy1.mono_bound (by grind)).seq hy2
  rw [mixedEmb_set]
  let base := r + 4 + (4 * L.qTab + 1)
  by_cases hscr_r : base ≤ reg.val ∧ reg.val < base + L.nScr
  · have hreg : reg = mixedScrReg hm ⟨reg.val - base, by omega⟩ := Fin.ext (by grind)
    have h0 : (emb x).regs reg = 0 := by
      rw [hreg]
      simp only [emb, mixedEmb, mixedExtra, mixedScrReg, embedData_regs_natAdd, Fin.append_right]
    have hz := hy2z reg hscr_r.1 hscr_r.2
    grind
  · rw [hy2p reg (by omega)]
    by_cases hreg_d : reg = Fin.castAdd (4 + ((4 * L.qTab + 1) + mScr)) d
    · subst hreg_d
      grind
    · have := hy1r reg hreg_d (fun j => Fin.ne_of_val_ne (by grind))
      grind

private theorem mixedStep_execBounded {F : MixedOpFamily} {ε : ℝ} {r w Lc Lf M : ℕ}
    (L : MixedLowering F StorageBackend.wordAligned ε) (mScr : ℕ) (hm : L.nScr ≤ mScr)
    (haw : max (L.aMax * Lf) L.w₀ ≤ w)
    (hok : ((mixedBankSpec L).bank M w Lc Lf).Ok w) (hflc : Fits w Lc) (hflf : Fits w Lf)
    (hfm : Fits w M) (hfw : Fits w w) {tabMem : ℕ → ℕ}
    (hrep : ((mixedBankSpec L).bank M w Lc Lf).Rep tabMem)
    (htab : ∀ a, M ≤ a → a < M + (mixedBankSpec L).extraWords Lc Lf → Fits w (tabMem a))
    (o : Op (F.toBasis .standard (some Lc) (some Lf)) r) {x y : Data r}
    (hb : o.BoundedAccess M x) (hinv : MixedInv M w x) (ho : o.eval w x = some y) :
    ExecBounded w (M + (mixedBankSpec L).extraWords Lc Lf)
        (compileMixedOp (capC? := some Lc) (capF? := some Lf) mScr hm L.emitOp o)
        (mixedEmb (mixedBankSpec L) mScr M Lc Lf w tabMem x)
        (mixedEmb (mixedBankSpec L) mScr M Lc Lf w tabMem y)
        (L.K + L.nScr) ∧ MixedInv M w y := by
  let B := mixedBankSpec L
  let emb := mixedEmb (r := r) B mScr M Lc Lf w tabMem
  have h1K : 1 ≤ L.K + L.nScr := L.one_le_K.trans (Nat.le_add_right _ _)
  have hinv_y : MixedInv M w y := ⟨(Exec.op ho).bounded hinv.1,
    fun a ha => ((ExecBoundedExact.op hb ho).mem_eq_of_ge ha).trans (hinv.2 a ha)⟩
  cases o with
  | const d v =>
    obtain ⟨hf, rfl⟩ : Fits w v ∧ x.set d v = y := by
      simpa only [Op.eval, Data.put, Option.ite_none_right_eq_some, Option.some.injEq] using ho
    exact ⟨((mixedEmb_set B mScr M Lc Lf w tabMem x d v).symm ▸
      ExecBounded.const (B := .standard) (L := M + B.extraWords Lc Lf) (x := emb x) hf).mono h1K,
      hinv_y⟩
  | copy d s =>
    obtain rfl : x.set d (x.regs s) = y := Option.some.inj ho
    have hstep1 := ExecBounded.copy (B := .standard) (w := w) (L := M + B.extraWords Lc Lf)
      (x := emb x) (d := Fin.castAdd _ d) (s := Fin.castAdd _ s)
    rw [mixedEmb_regs_caller, ← mixedEmb_set] at hstep1
    exact ⟨hstep1.mono h1K, hinv_y⟩
  | load d a =>
    obtain rfl : x.set d (x.mem (x.regs a)) = y := Option.some.inj ho
    have hstep1 := ExecBounded.load (B := .standard) (w := w) (L := M + B.extraWords Lc Lf)
      (x := emb x) (d := Fin.castAdd _ d) (a := Fin.castAdd _ a)
      ((mixedEmb_regs_caller B mScr M Lc Lf w tabMem x a).symm ▸ hb.trans_le (Nat.le_add_right _ _))
    rw [show (emb x).mem ((emb x).regs (Fin.castAdd _ a)) = x.mem (x.regs a) from by
      simp only [emb, mixedEmb, embedData_regs_castAdd, memInsert, show x.regs a < M from hb,
        ↓reduceIte], ← mixedEmb_set] at hstep1
    exact ⟨hstep1.mono h1K, hinv_y⟩
  | store a s =>
    obtain rfl : x.write (x.regs a) (x.regs s) = y := Option.some.inj ho
    have hstep1 := ExecBounded.store (B := .standard) (w := w) (L := M + B.extraWords Lc Lf)
      (x := emb x) (a := Fin.castAdd _ a) (s := Fin.castAdd _ s)
      ((mixedEmb_regs_caller B mScr M Lc Lf w tabMem x a).symm ▸ hb.trans_le (Nat.le_add_right _ _))
    rw [show (emb x).write ((emb x).regs (Fin.castAdd _ a)) ((emb x).regs (Fin.castAdd _ s)) =
        emb (x.write (x.regs a) (x.regs s)) from Data.ext rfl (by
      simp only [emb, mixedEmb, embedData_regs_castAdd, Data.write_mem]
      rw [← memInsert_update_shiftAddr, shiftAddr_lt hb])] at hstep1
    exact ⟨hstep1.mono h1K, hinv_y⟩
  | alu f d args =>
    cases f with
    | inl f =>
      exact ⟨(ExecBounded.op (B := .standard) (w := w) (L := M + B.extraWords Lc Lf)
        (o := .alu f (Fin.castAdd _ d) (fun i => Fin.castAdd _ (args i))) trivial
        (lift_stdAlu_eval (B := .standard) (Fin.castAdd _) emb
          (fun i v => (mixedEmb_set B mScr M Lc Lf w tabMem x i v).symm)
          (show (Op.alu f d args : Op .standard r).eval w x = some y from ho))).mono h1K,
        hinv_y⟩
    | inr i =>
      exact ⟨mixedStep_alu_inr L mScr hm haw hok hflc hflf hfm hfw hrep htab i d args hinv.1 ho,
        hinv_y⟩

private theorem mixedPrefix_eq_emb_regs {qTab r : ℕ} (B : BankSpec qTab) (mScr : ℕ)
    (hm : B.buildScr ≤ mScr) {w M Lc Lf : ℕ} {x : Data r}
    {d y1 y2 : Data (r + (4 + ((4 * qTab + 1) + mScr)))}
    (hd_x : ∀ i : Fin r, d.regs (Fin.castAdd _ i) = x.regs i)
    (henv1 : y1.regs ∘ mixedEnvReg = (B.bank M w Lc Lf).env)
    (hm1 : y1.regs ⟨r + 2, by omega⟩ = M) (hlc1 : y1.regs ⟨r, by omega⟩ = Lc)
    (hlf1 : y1.regs ⟨r + 1, by omega⟩ = Lf) (hw1 : y1.regs ⟨r + 3, by omega⟩ = w)
    (hpres1 : ∀ reg, (∀ u, mixedEnvReg u ≠ reg) → (∀ j, mixedScrReg hm j ≠ reg) →
      y1.regs reg = d.regs reg)
    (hy2p : ∀ i, i.val < r + 4 + (4 * qTab + 1) ∨ r + 4 + (4 * qTab + 1) + mScr ≤ i.val →
      y2.regs i = y1.regs i)
    (hy2z : ∀ j, r + 4 + (4 * qTab + 1) ≤ j.val → j.val < r + 4 + (4 * qTab + 1) + mScr →
      y2.regs j = 0) :
    y2.regs = (mixedEmb B mScr M Lc Lf w y2.mem x).regs := by
  refine funext fun reg => ?_
  cases reg using Fin.addCases with
  | left i =>
    simpa only [mixedEmb, embedData_regs_castAdd] using (hy2p _ (Or.inl (by grind))).trans
      ((hpres1 _ (fun u => Fin.ne_of_val_ne (by grind))
        (mixedScrReg_ne_castAdd hm · i)).trans (hd_x i))
  | right k =>
    cases k using Fin.addCases with
    | left j =>
      have hy2 := hy2p (Fin.natAdd r (Fin.castAdd _ j)) (Or.inl (by grind))
      simp only [mixedEmb, mixedExtra, embedData_regs_natAdd, Fin.append_left]
      fin_cases j <;> simpa only [Fin.natAdd, Fin.castAdd, Fin.mk_zero] using
        hy2.trans (by first | exact hlc1 | exact hlf1 | exact hm1 | exact hw1)
    | right k' =>
      cases k' using Fin.addCases with
      | left u =>
        simpa only [mixedEmb, mixedExtra, mixedEnvReg, embedData_regs_natAdd, Fin.append_right,
          Fin.append_left] using (hy2p (mixedEnvReg u) (Or.inl (by grind))).trans (congrFun henv1 u)
      | right s =>
        simpa only [mixedEmb, mixedExtra, embedData_regs_natAdd, Fin.append_right] using
          hy2z (Fin.natAdd r (Fin.natAdd 4 (Fin.natAdd (4 * qTab + 1) s))) (by grind) (by grind)

private theorem mixedPrefix_eq_emb_mem {qTab r : ℕ} (B : BankSpec qTab) (mScr : ℕ)
    {w M Lc Lf : ℕ} {x : Data r}
    {d y1 y2 : Data (r + (4 + ((4 * qTab + 1) + mScr)))}
    (hd_mlt : ∀ a < M, d.mem a = x.mem a) (hd_mge : ∀ a, M ≤ a → d.mem a = 0)
    (hx_mge : ∀ a, M ≤ a → x.mem a = 0)
    (hout1 : ∀ a, a < M ∨ M + B.extraWords Lc Lf ≤ a → y1.mem a = d.mem a)
    (hy2m : y2.mem = y1.mem) :
    y2.mem = (mixedEmb B mScr M Lc Lf w y2.mem x).mem := by
  ext a
  have := hd_mlt a
  have := hd_mge a
  have := hx_mge (a - B.extraWords Lc Lf)
  have := hout1 a
  grind

private theorem mixedPrefix_execBounded {qTab r : ℕ} (B : BankSpec qTab) (mScr : ℕ)
    (hm : B.buildScr ≤ mScr) {w M Lc Lf : ℕ} (hw0 : B.w₀ ≤ w)
    (hfit : Fits w (M + B.extraWords Lc Lf))
    (hprog : ∀ t, (B.prog t).length ≤ 2 ^ w) {x : Data r}
    {d : Data (r + (4 + ((4 * qTab + 1) + mScr)))}
    (hd_bd : d.Bounded w) (hd_x : ∀ i : Fin r, d.regs (Fin.castAdd _ i) = x.regs i)
    (hd_lc : d.regs ⟨r, by omega⟩ = Lc) (hd_lf : d.regs ⟨r + 1, by omega⟩ = Lf)
    (hd_m : d.regs ⟨r + 2, by omega⟩ = M) (hd_w : d.regs ⟨r + 3, by omega⟩ = w)
    (hd_mlt : ∀ a < M, d.mem a = x.mem a) (hd_mge : ∀ a, M ≤ a → d.mem a = 0)
    (hx_mge : ∀ a, M ≤ a → x.mem a = 0) :
    ∃ y, ExecBounded w (M + B.extraWords Lc Lf)
        (.seq (buildBankCode B mixedEnvReg ⟨r + 2, by omega⟩ ⟨r, by omega⟩ ⟨r + 1, by omega⟩
            ⟨r + 3, by omega⟩ (mixedScrReg hm))
          (clearRangeCode (r + 4 + (4 * qTab + 1)) mScr (by omega)))
        d y (B.buildTime Lc Lf + mScr) ∧
      y = mixedEmb B mScr M Lc Lf w y.mem x ∧
      (B.bank M w Lc Lf).Rep y.mem ∧
      ∀ a, M ≤ a → a < M + B.extraWords Lc Lf → Fits w (y.mem a) := by
  obtain ⟨y1, hy1, henv1, hrep1, _, hout1, hm1, hlc1, hlf1, hw1, hpres1⟩ :=
    buildBankCode_execBounded B mixedEnvReg ⟨r + 2, by omega⟩ ⟨r, by omega⟩ ⟨r + 1, by omega⟩
      ⟨r + 3, by omega⟩ (mixedScrReg hm) hw0 hfit hprog mixedEnvReg_inj
      (mixedScrReg_inj hm)
      (fun u j => (mixedScrReg_ne_env hm j u).symm)
      (fun u => ⟨Fin.ne_of_val_ne (by grind), Fin.ne_of_val_ne (by grind),
        Fin.ne_of_val_ne (by grind), Fin.ne_of_val_ne (by grind)⟩)
      (fun j => ⟨Fin.ne_of_val_ne (by grind), Fin.ne_of_val_ne (by grind),
        Fin.ne_of_val_ne (by grind), Fin.ne_of_val_ne (by grind)⟩)
      hd_m hd_lc hd_lf hd_w (fun a ha1 _ => hd_mge a ((Nat.le_add_right _ _).trans ha1))
  obtain ⟨y2, hy2, hy2m, hy2p, hy2z⟩ :=
    clearRangeCode_execBounded (B := .standard) (w := w) (L := M + B.extraWords Lc Lf)
      (r + 4 + (4 * qTab + 1)) mScr (by omega) y1
  have hy1_bd : y1.Bounded w := hy1.bounded hd_bd
  refine ⟨y2, hy1.seq hy2, Data.ext (mixedPrefix_eq_emb_regs B mScr hm hd_x henv1 hm1 hlc1 hlf1
      hw1 hpres1 hy2p hy2z) (mixedPrefix_eq_emb_mem B mScr hd_mlt hd_mge hx_mge hout1 hy2m),
    hy2m ▸ hrep1, fun a _ _ => hy2m ▸ hy1_bd.2 a⟩


/-! ## §2. Core `n`-Free Reductions -/

private noncomputable def mixedCompiled {F : MixedOpFamily} {qTab nScr r : ℕ}
    (B : BankSpec qTab) (mScr : ℕ) (hmB : B.buildScr ≤ mScr) (hmS : nScr ≤ mScr)
    (emitOp : ∀ {r' : ℕ}, (Fin (4 * qTab + 1) → Fin r') → Fin (F.qCompat + F.qFriendly) →
      Fin r' → Fin r' → Fin r' → (Fin nScr → Fin r') → Code .standard r')
    (c : Code (F.toBasis .standard none none) r) :
    Code .standard (r + (4 + ((4 * qTab + 1) + mScr))) :=
  .seq (.seq (buildBankCode B mixedEnvReg ⟨r + 2, by omega⟩ ⟨r, by omega⟩ ⟨r + 1, by omega⟩
        ⟨r + 3, by omega⟩ (mixedScrReg hmB))
      (clearRangeCode (r + 4 + (4 * qTab + 1)) mScr (by omega)))
    (expandCode (compileMixedOp (capC? := none) (capF? := none) mScr hmS emitOp)
      (Fin.castAdd _) c)

private theorem mixedCompiled_not_readsWidth {F : MixedOpFamily} {qTab nScr r : ℕ}
    (B : BankSpec qTab) (mScr : ℕ) (hmB : B.buildScr ≤ mScr) (hmS : nScr ≤ mScr)
    (emitOp : ∀ {r' : ℕ}, (Fin (4 * qTab + 1) → Fin r') → Fin (F.qCompat + F.qFriendly) →
      Fin r' → Fin r' → Fin r' → (Fin nScr → Fin r') → Code .standard r')
    (hnw : ∀ {r'} env i rk rx dst scr,
      ¬(emitOp (r' := r') env i rk rx dst scr).ReadsWidth)
    {c : Code (F.toBasis .standard none none) r} (hc : ¬c.ReadsWidth) :
    ¬(mixedCompiled B mScr hmB hmS emitOp c).ReadsWidth := by
  intro h
  rcases h with (h | h) | h
  · exact buildBankCode_not_readsWidth B _ _ _ _ _ _ h
  · exact clearRangeCode_not_readsWidth _ _ _ h
  · exact compileMixed_not_readsWidth mScr hmS emitOp hnw hc h

private theorem elimMixed_run_core {F : MixedOpFamily} {ε : ℝ} {r : ℕ}
    (L : MixedLowering F StorageBackend.wordAligned ε)
    (mScr : ℕ) (hmB : (mixedBankSpec L).buildScr ≤ mScr) (hmS : L.nScr ≤ mScr)
    {w Lc Lf M T : ℕ} {c : Code (F.toBasis .standard none none) r} {x y : Data r}
    {d : Data (r + (4 + ((4 * L.qTab + 1) + mScr)))}
    (hw0 : (mixedBankSpec L).w₀ ≤ w) (haw_step : max (L.aMax * Lf) L.w₀ ≤ w)
    (hprog_all : ∀ t, ((mixedBankSpec L).prog t).length ≤ 2 ^ w)
    (hok : ((mixedBankSpec L).bank M w Lc Lf).Ok w) (hfw : Fits w w)
    (hfit : Fits w (M + (mixedBankSpec L).extraWords Lc Lf))
    (hd_bd : d.Bounded w)
    (hd_x : ∀ i : Fin r, d.regs (Fin.castAdd (4 + ((4 * L.qTab + 1) + mScr)) i) = x.regs i)
    (hd_lc : d.regs ⟨r, by omega⟩ = Lc) (hd_lf : d.regs ⟨r + 1, by omega⟩ = Lf)
    (hd_m : d.regs ⟨r + 2, by omega⟩ = M) (hd_w : d.regs ⟨r + 3, by omega⟩ = w)
    (hd_mlt : ∀ a < M, d.mem a = x.mem a) (hd_mge : ∀ a, M ≤ a → d.mem a = 0)
    (hex : ExecBounded w M (capMixedCode Lc Lf c) x y T) :
    ∃ y', ExecBounded w (M + (mixedBankSpec L).extraWords Lc Lf)
        (mixedCompiled (mixedBankSpec L) mScr hmB hmS L.emitOp c) d y'
        ((L.K + L.nScr) * T + ((mixedBankSpec L).buildTime Lc Lf + mScr)) ∧
      (∀ i : Fin r, y'.regs (Fin.castAdd (4 + ((4 * L.qTab + 1) + mScr)) i) = y.regs i) ∧
      (∀ a < M, y'.mem a = y.mem a) := by
  let B := mixedBankSpec L
  let x0 := clipData M x
  obtain ⟨y0, hy0, hy0_eq, hrep, htab⟩ :=
    mixedPrefix_execBounded B mScr hmB hw0 hfit hprog_all (x := x0) hd_bd hd_x
      hd_lc hd_lf hd_m hd_w (fun a ha => by grind [hd_mlt a ha])
      hd_mge (fun a ha => by grind)
  have hinv0 : MixedInv M w x0 := clipData_inv_of_d hd_bd hd_x hd_mlt
  obtain ⟨hy', _⟩ := expandCode_execBounded_inv (mixedEmb B mScr M Lc Lf w y0.mem)
    (MixedInv M w) (fun _ => True) (L.one_le_K.trans (Nat.le_add_right _ _))
    (mixedEmb_cond B mScr M Lc Lf w y0.mem)
    (fun o u v _ hb hi ho => mixedStep_execBounded L mScr hmS haw_step hok
      (hd_lc ▸ hd_bd.1 _) (hd_lf ▸ hd_bd.1 _) (hd_m ▸ hd_bd.1 _) hfw hrep htab o hb hi ho)
    (c := capMixedCode Lc Lf c) (Code.allOps_true _) hinv0 (execBounded_clipMem hex)
  rw [← hy0_eq, expand_compileMixedOp_capMixedCode] at hy'
  refine ⟨_, (hy0.seq hy').mono (by rw [Nat.add_comm]), fun i => ?_, fun a ha => ?_⟩
  · exact mixedEmb_regs_caller _ _ _ _ _ _ _ _ i
  · simp only [mixedEmb, memInsert, ha, ↓reduceIte, clipData]

/-- Deterministic `n`-free Four-Russians elimination parameterized by a `MixedLowering` witness,
shared by `elimMixed_execBounded` and callers supplying an explicit lowering. -/
theorem elimMixed_execBounded_of_lowering (F : MixedOpFamily) {r : ℕ}
    (c : Code (F.toBasis .standard none none) r) {ε : ℝ}
    (L : MixedLowering F StorageBackend.wordAligned ε) :
    ∃ (rAux wMin K' C : ℕ) (extra build : ℕ → ℕ → ℕ)
      (compiled : Code .standard (r + (4 + rAux))),
      (¬c.ReadsWidth → ¬compiled.ReadsWidth) ∧ L.cMax + 1 ≤ wMin ∧
      (∀ Lc Lf,
        ((extra Lc Lf : ℕ) : ℝ) ≤
          (C : ℝ) * ((2 : ℝ) ^ ((L.cMax + 1) * Lc) + (2 : ℝ) ^ (ε * Lf)) ∧
        ((build Lc Lf : ℕ) : ℝ) ≤
          (C : ℝ) * ((2 : ℝ) ^ ((L.cMax + 1) * Lc) + (2 : ℝ) ^ (ε * Lf))) ∧
      ∀ {w Lc Lf M T : ℕ} {x y : Data r} {d : Data (r + (4 + rAux))},
        max (L.aMax * Lf) wMin ≤ w → Fits w (M + extra Lc Lf) → d.Bounded w →
        (∀ i : Fin r, d.regs (Fin.castAdd (4 + rAux) i) = x.regs i) →
        d.regs ⟨r, by omega⟩ = Lc → d.regs ⟨r + 1, by omega⟩ = Lf →
        d.regs ⟨r + 2, by omega⟩ = M → d.regs ⟨r + 3, by omega⟩ = w →
        (∀ a < M, d.mem a = x.mem a) → (∀ a, M ≤ a → d.mem a = 0) →
        ExecBounded w M (capMixedCode Lc Lf c) x y T →
        ∃ y', ExecBounded w (M + extra Lc Lf) compiled d y' (K' * T + build Lc Lf) ∧
          (∀ i : Fin r, y'.regs (Fin.castAdd (4 + rAux) i) = y.regs i) ∧
          (∀ a < M, y'.mem a = y.mem a) := by
  let B := mixedBankSpec L
  let mScr := max B.buildScr L.nScr
  obtain ⟨C0, hsum⟩ := L.size_bound
  refine ⟨(4 * L.qTab + 1) + mScr, mixedWMin L, L.K + L.nScr,
    2 * C0 + B.buildCostConst * (C0 + 1) + mScr, B.extraWords,
    fun Lc Lf => B.buildTime Lc Lf + mScr,
    mixedCompiled B mScr (le_max_left _ _) (le_max_right _ _) L.emitOp c,
    fun hc => mixedCompiled_not_readsWidth B mScr _ _ L.emitOp L.not_readsWidth hc,
    (le_max_right _ _).trans (le_max_left _ _),
    sum_pow_bound_extra_build L hsum mScr, ?_⟩
  intro w Lc Lf M T x y d haw hfit hd_bd hd_x hd_lc hd_lf hd_m hd_w hd_mlt hd_mge hex
  obtain ⟨hw0, hprog_all, hok, hfw⟩ := elimMixed_prefix_bounds' L haw hfit
  exact elimMixed_run_core L mScr (le_max_left _ _) (le_max_right _ _)
    hw0 (max_le ((le_max_left _ _).trans haw) hw0) hprog_all hok hfw
    hfit hd_bd hd_x hd_lc hd_lf hd_m hd_w hd_mlt hd_mge hex

/-- Core deterministic `n`-free Four-Russians elimination theorem in Layout B (`tabBase = M`). -/
theorem elimMixed_execBounded (F : MixedOpFamily) {r : ℕ}
    (c : Code (F.toBasis .standard none none) r) {ε : ℝ} (hε : 0 < ε) :
    ∃ (rAux aMax cMax wMin K C : ℕ) (extra build : ℕ → ℕ → ℕ)
      (compiled : Code .standard (r + (4 + rAux))),
      (¬c.ReadsWidth → ¬compiled.ReadsWidth) ∧ cMax + 1 ≤ wMin ∧
      (∀ Lc Lf,
        ((extra Lc Lf : ℕ) : ℝ) ≤ (C : ℝ) * ((2 : ℝ) ^ ((cMax + 1) * Lc) + (2 : ℝ) ^ (ε * Lf)) ∧
        ((build Lc Lf : ℕ) : ℝ) ≤ (C : ℝ) * ((2 : ℝ) ^ ((cMax + 1) * Lc) + (2 : ℝ) ^ (ε * Lf))) ∧
      ∀ {w Lc Lf M T : ℕ} {x y : Data r} {d : Data (r + (4 + rAux))},
        max (aMax * Lf) wMin ≤ w → Fits w (M + extra Lc Lf) → d.Bounded w →
        (∀ i : Fin r, d.regs (Fin.castAdd (4 + rAux) i) = x.regs i) →
        d.regs ⟨r, by omega⟩ = Lc → d.regs ⟨r + 1, by omega⟩ = Lf →
        d.regs ⟨r + 2, by omega⟩ = M → d.regs ⟨r + 3, by omega⟩ = w →
        (∀ a < M, d.mem a = x.mem a) → (∀ a, M ≤ a → d.mem a = 0) →
        ExecBounded w M (capMixedCode Lc Lf c) x y T →
        ∃ y', ExecBounded w (M + extra Lc Lf) compiled d y' (K * T + build Lc Lf) ∧
          (∀ i : Fin r, y'.regs (Fin.castAdd (4 + rAux) i) = y.regs i) ∧
          (∀ a < M, y'.mem a = y.mem a) := by
  obtain ⟨L⟩ := F.exists_lowering StorageBackend.wordAligned hε
  obtain ⟨rAux, wMin, K', C, extra, build, compiled, hnw', hwMin, hbd, hrun⟩ :=
    elimMixed_execBounded_of_lowering F c L
  exact ⟨rAux, L.aMax, L.cMax, wMin, K', C, extra, build, compiled, hnw', hwMin, hbd, hrun⟩

private theorem pmf_map_projMixed_eq_self {qTab r : ℕ} (B : BankSpec qTab)
    (mScr M Lc Lf w : ℕ) (tabMem : ℕ → ℕ) {μ : PMF (Data r)}
    (hzero : ∀ y ∈ μ.support, MixedInv M w y) :
    (μ.map (mixedEmb B mScr M Lc Lf w tabMem)).map (projMixed M) = μ := by
  rw [PMF.map_comp]
  refine (Cslib.Probability.PMF.map_congr_on_support μ _ id fun z hz => ?_).trans (PMF.map_id μ)
  exact Data.ext (funext fun i => by grind) (funext fun b => by
    have := (hzero z hz).2 b
    grind)

private theorem elimMixed_rand_core {F : MixedOpFamily} {ε : ℝ} {r : ℕ}
    (L : MixedLowering F StorageBackend.wordAligned ε)
    (mScr : ℕ) (hmB : (mixedBankSpec L).buildScr ≤ mScr) (hmS : L.nScr ≤ mScr)
    {w Lc Lf M : ℕ} {c : Code (F.toBasis .standard none none) r} {x : Data r}
    {d : Data (r + (4 + ((4 * L.qTab + 1) + mScr)))} {m : ProbComp (Data r × ℕ)}
    (hw0 : (mixedBankSpec L).w₀ ≤ w) (haw_step : max (L.aMax * Lf) L.w₀ ≤ w)
    (hprog_all : ∀ t, ((mixedBankSpec L).prog t).length ≤ 2 ^ w)
    (hok : ((mixedBankSpec L).bank M w Lc Lf).Ok w) (hfw : Fits w w)
    (hfit : Fits w (M + (mixedBankSpec L).extraWords Lc Lf))
    (hd_bd : d.Bounded w)
    (hd_x : ∀ i : Fin r, d.regs (Fin.castAdd (4 + ((4 * L.qTab + 1) + mScr)) i) = x.regs i)
    (hd_lc : d.regs ⟨r, by omega⟩ = Lc) (hd_lf : d.regs ⟨r + 1, by omega⟩ = Lf)
    (hd_m : d.regs ⟨r + 2, by omega⟩ = M) (hd_w : d.regs ⟨r + 3, by omega⟩ = w)
    (hd_mlt : ∀ a < M, d.mem a = x.mem a) (hd_mge : ∀ a, M ≤ a → d.mem a = 0)
    (hm_run : ExecRandBounded w M (capMixedCode Lc Lf c) x m) :
    ∃ m', ExecRandBounded w (M + (mixedBankSpec L).extraWords Lc Lf)
        (mixedCompiled (mixedBankSpec L) mScr hmB hmS L.emitOp c) d m' ∧
      (m'.eval.map (fun z => projMixed M z.1)) = (m.eval.map fun z => clipData M z.1) ∧
      ProbComp.expect m' (fun z => (z.2 : ℝ≥0∞)) ≤
        ((L.K + L.nScr : ℕ) : ℝ≥0∞) * ProbComp.expect m (fun z => (z.2 : ℝ≥0∞)) +
          (((mixedBankSpec L).buildTime Lc Lf + mScr : ℕ) : ℝ≥0∞) := by
  let B := mixedBankSpec L
  obtain ⟨y0, ⟨n0, hn0, he0⟩, hy0_eq, hrep, htab⟩ :=
    mixedPrefix_execBounded B mScr hmB hw0 hfit hprog_all (x := clipData M x)
      hd_bd hd_x hd_lc hd_lf
      hd_m hd_w (fun a ha => by grind [hd_mlt a ha])
      hd_mge (fun a ha => by grind)
  have hinv0 : MixedInv M w (clipData M x) := clipData_inv_of_d hd_bd hd_x hd_mlt
  obtain ⟨m2, hm2, hev2, hexp2, _⟩ := expandCode_execRandBounded_inv
    (mixedEmb B mScr M Lc Lf w y0.mem) (MixedInv M w) (fun _ => True)
    (L.one_le_K.trans (Nat.le_add_right _ _))
    (mixedEmb_set B mScr M Lc Lf w y0.mem) (fun _ dst src _ hi hv => mixedInv_set dst src hi hv)
    (fun o u v _ hb hi ho => mixedStep_execBounded L mScr hmS haw_step hok
      (hd_lc ▸ hd_bd.1 _) (hd_lf ▸ hd_bd.1 _) (hd_m ▸ hd_bd.1 _) hfw hrep htab o hb hi ho)
    (c := capMixedCode Lc Lf c) (Code.allOps_true _) hinv0 (execRandBounded_clipMem hm_run)
  rw [← hy0_eq, expand_compileMixedOp_capMixedCode] at hm2
  let m' : ProbComp (Data (r + (4 + ((4 * L.qTab + 1) + mScr))) × ℕ) :=
    (fun v => (v.1, n0 + v.2)) <$> m2
  have hm' : ExecRandBounded w (M + B.extraWords Lc Lf)
      (mixedCompiled B mScr hmB hmS L.emitOp c) d m' := by
    simpa only [m', mixedCompiled, pure_bind, ← bind_pure_comp] using
      ExecRandBounded.seq (ExecRandBounded.of_execBoundedExact he0) (m₂ := fun _ => m2)
        fun z hz => by
          rw [← ProbComp.support_eval, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hz
          subst hz
          exact hm2
  refine ⟨m', hm', ?_, ?_⟩
  · have hpmf : (m'.eval.map (fun z => projMixed M z.1)) =
        ((Prod.fst <$> m2).eval.map (projMixed M)) := by
      simp only [m', ProbComp.eval_map, PMF.map_comp, Function.comp_def]
    rw [hpmf, hev2]
    simp only [ProbComp.eval_map, PMF.map_comp, Function.comp_def, projMixed_mixedEmb]
    exact congrArg (PMF.map · m.eval) (funext fun z => Data.ext rfl (funext fun a => by grind))
  · simp only [m', ProbComp.expect_map, Nat.cast_add, ProbComp.expect_add, ProbComp.expect_const]
    have hexp_clip : ProbComp.expect ((fun z : Data r × ℕ => (clipData M z.1, z.2)) <$> m)
        (fun z => (z.2 : ℝ≥0∞)) = ProbComp.expect m (fun z => (z.2 : ℝ≥0∞)) := by
      simp only [ProbComp.expect_map]
    rw [hexp_clip] at hexp2
    rw [add_comm]
    simpa only [Nat.cast_add] using add_le_add hexp2 (Nat.cast_le.mpr hn0)

/-- Randomized `n`-free Four-Russians elimination theorem in Layout B (`tabBase = M`). -/
theorem elimMixed_execRandBounded (F : MixedOpFamily) {r : ℕ}
    (c : Code (F.toBasis .standard none none) r) {ε : ℝ} (hε : 0 < ε) :
    ∃ (rAux aMax cMax wMin K C : ℕ) (extra build : ℕ → ℕ → ℕ)
      (compiled : Code .standard (r + (4 + rAux))),
      (¬c.ReadsWidth → ¬compiled.ReadsWidth) ∧ cMax + 1 ≤ wMin ∧
      (∀ Lc Lf,
        ((extra Lc Lf : ℕ) : ℝ) ≤ (C : ℝ) * ((2 : ℝ) ^ ((cMax + 1) * Lc) + (2 : ℝ) ^ (ε * Lf)) ∧
        ((build Lc Lf : ℕ) : ℝ) ≤ (C : ℝ) * ((2 : ℝ) ^ ((cMax + 1) * Lc) + (2 : ℝ) ^ (ε * Lf))) ∧
      ∀ {w Lc Lf M : ℕ} {x : Data r} {d : Data (r + (4 + rAux))} {m : ProbComp (Data r × ℕ)},
        max (aMax * Lf) wMin ≤ w → Fits w (M + extra Lc Lf) → d.Bounded w →
        (∀ i : Fin r, d.regs (Fin.castAdd (4 + rAux) i) = x.regs i) →
        d.regs ⟨r, by omega⟩ = Lc → d.regs ⟨r + 1, by omega⟩ = Lf →
        d.regs ⟨r + 2, by omega⟩ = M → d.regs ⟨r + 3, by omega⟩ = w →
        (∀ a < M, d.mem a = x.mem a) → (∀ a, M ≤ a → d.mem a = 0) →
        ExecRandBounded w M (capMixedCode Lc Lf c) x m →
        ∃ m', ExecRandBounded w (M + extra Lc Lf) compiled d m' ∧
          (m'.eval.map (fun z => projMixed M z.1)) = (m.eval.map fun z => clipData M z.1) ∧
          ProbComp.expect m' (fun z => (z.2 : ℝ≥0∞)) ≤
            (K : ℝ≥0∞) * ProbComp.expect m (fun z => (z.2 : ℝ≥0∞)) + (build Lc Lf : ℝ≥0∞) := by
  obtain ⟨L⟩ := F.exists_lowering StorageBackend.wordAligned hε
  let B := mixedBankSpec L
  let mScr := max B.buildScr L.nScr
  obtain ⟨C0, hsum⟩ := L.size_bound
  refine ⟨(4 * L.qTab + 1) + mScr, L.aMax, L.cMax, mixedWMin L, L.K + L.nScr,
    2 * C0 + B.buildCostConst * (C0 + 1) + mScr, B.extraWords,
    fun Lc Lf => B.buildTime Lc Lf + mScr,
    mixedCompiled B mScr (le_max_left _ _) (le_max_right _ _) L.emitOp c,
    fun hc => mixedCompiled_not_readsWidth B mScr _ _ L.emitOp L.not_readsWidth hc,
    (le_max_right _ _).trans (le_max_left _ _),
    sum_pow_bound_extra_build L hsum mScr, ?_⟩
  intro w Lc Lf M x d m haw hfit hd_bd hd_x hd_lc hd_lf hd_m hd_w hd_mlt hd_mge hm_run
  obtain ⟨hw0, hprog_all, hok, hfw⟩ := elimMixed_prefix_bounds' L haw hfit
  exact elimMixed_rand_core L mScr (le_max_left _ _) (le_max_right _ _)
    hw0 (max_le ((le_max_left _ _).trans haw) hw0) hprog_all hok hfw
    hfit hd_bd hd_x hd_lc hd_lf hd_m hd_w hd_mlt hd_mge hm_run

/-- Distributional `n`-free Four-Russians elimination parameterized by a `MixedLowering` witness,
shared by `elimMixed_execCodeDist` and callers supplying an explicit lowering. -/
theorem elimMixed_execCodeDist_of_lowering (F : MixedOpFamily) {r : ℕ}
    (c : Code (F.toBasis .standard none none) r) {ε : ℝ}
    (L : MixedLowering F StorageBackend.wordAligned ε) :
    ∃ (rAux wMin K' C : ℕ) (extra build : ℕ → ℕ → ℕ)
      (compiled : Code .standard (r + (4 + rAux))),
      (¬c.ReadsWidth → ¬compiled.ReadsWidth) ∧ L.cMax + 1 ≤ wMin ∧
      (∀ Lc Lf,
        ((extra Lc Lf : ℕ) : ℝ) ≤
          (C : ℝ) * ((2 : ℝ) ^ ((L.cMax + 1) * Lc) + (2 : ℝ) ^ (ε * Lf)) ∧
        ((build Lc Lf : ℕ) : ℝ) ≤
          (C : ℝ) * ((2 : ℝ) ^ ((L.cMax + 1) * Lc) + (2 : ℝ) ^ (ε * Lf))) ∧
      ∀ (Inv : Data r → Prop) {w Lc Lf M : ℕ} {x : Data r} {d : Data (r + (4 + rAux))}
        {μ : PMF (Data r)} {T : ℝ≥0∞},
        max (L.aMax * Lf) wMin ≤ w → Fits w (M + extra Lc Lf) → d.Bounded w →
        (∀ i : Fin r, d.regs (Fin.castAdd (4 + rAux) i) = x.regs i) →
        d.regs ⟨r, by omega⟩ = Lc → d.regs ⟨r + 1, by omega⟩ = Lf →
        d.regs ⟨r + 2, by omega⟩ = M → d.regs ⟨r + 3, by omega⟩ = w →
        (∀ a < M, d.mem a = x.mem a) → (∀ a, M ≤ a → d.mem a = 0) →
        (∀ a, M ≤ a → x.mem a = 0) →
        Inv x →
        (∀ z dst src v, Inv z → v ≤ z.regs src → Inv (z.set dst v)) →
        ∀ (opOk : Op (F.toBasis .standard (some Lc) (some Lf)) r → Prop),
          Code.AllOps opOk (capMixedCode Lc Lf c) →
          (∀ o, opOk o → ∀ z y, Inv z → o.eval w z = some y → o.BoundedAccess M z ∧ Inv y) →
          ExecCodeDist w (capMixedCode Lc Lf c) x μ T →
          ∃ μ', ExecCodeDist w compiled d μ' ((K' : ℝ≥0∞) * T + (build Lc Lf : ℝ≥0∞)) ∧
            (μ'.map (projMixed M)) = μ ∧
            ∀ y ∈ μ.support, y.Bounded w ∧ ∀ a, M ≤ a → y.mem a = 0 := by
  let B := mixedBankSpec L
  let mScr := max B.buildScr L.nScr
  obtain ⟨C0, hsum⟩ := L.size_bound
  refine ⟨(4 * L.qTab + 1) + mScr, mixedWMin L, L.K + L.nScr,
    2 * C0 + B.buildCostConst * (C0 + 1) + mScr, B.extraWords,
    fun Lc Lf => B.buildTime Lc Lf + mScr,
    mixedCompiled B mScr (le_max_left _ _) (le_max_right _ _) L.emitOp c,
    fun hc => mixedCompiled_not_readsWidth B mScr _ _ L.emitOp L.not_readsWidth hc,
    (le_max_right _ _).trans (le_max_left _ _),
    sum_pow_bound_extra_build L hsum mScr, ?_⟩
  intro Inv w Lc Lf M x d μ T haw hfit hd_bd hd_x hd_lc hd_lf hd_m hd_w
    hd_mlt hd_mge hx_mge hInv_x hInv_set opOk hCode hInv_op hdist
  obtain ⟨hw0, hprog_all, hok, hfw⟩ := elimMixed_prefix_bounds' L haw hfit
  have hclip : clipData M x = x := Data.ext rfl (funext fun a => by grind [hx_mge a])
  obtain ⟨y0, ⟨n0, hn0, he0⟩, hy0_eq, hrep, htab⟩ :=
    mixedPrefix_execBounded B mScr (le_max_left _ _) hw0 hfit hprog_all
      hd_bd hd_x hd_lc hd_lf hd_m hd_w hd_mlt hd_mge hx_mge
  obtain ⟨hcd, hsup⟩ := expandCode_execCodeDist_inv
    (K := L.K + L.nScr)
    (compileOp := compileMixedOp (capC? := some Lc) (capF? := some Lf)
      mScr (le_max_right _ _) L.emitOp)
    (mixedEmb B mScr M Lc Lf w y0.mem)
    (mixedEmb_injective B mScr M Lc Lf w y0.mem) (fun z => Inv z ∧ MixedInv M w z)
    opOk (L.one_le_K.trans (Nat.le_add_right _ _))
    (mixedEmb_set B mScr M Lc Lf w y0.mem)
    (fun z dst src _ hz hv => ⟨hInv_set z dst src _ hz.1 hv, mixedInv_set dst src hz.2 hv⟩)
    (fun o u v hoOk hu ho => by
      obtain ⟨hb, hi'⟩ := hInv_op o hoOk u v hu.1 ho
      obtain ⟨hy', hm'⟩ := mixedStep_execBounded L mScr (le_max_right _ _)
        (max_le ((le_max_left _ _).trans haw) hw0) hok (hd_lc ▸ hd_bd.1 _)
        (hd_lf ▸ hd_bd.1 _) (hd_m ▸ hd_bd.1 _) hfw hrep htab o hb hu.2 ho
      exact ⟨hy'.toExecWithin, hi', hm'⟩)
    (c := capMixedCode Lc Lf c) hCode
    ⟨hInv_x, hclip ▸ clipData_inv_of_d hd_bd hd_x hd_mlt⟩ hdist
  rw [← hy0_eq, expand_compileMixedOp_capMixedCode] at hcd
  have hpre : ExecCodeDist w _ d (PMF.pure y0) (B.buildTime Lc Lf + mScr : ℕ) :=
    ExecCodeDist.of_execWithin (ExecBounded.toExecWithin ⟨n0, hn0, he0⟩)
  have hseq : ExecCodeDist w
      (mixedCompiled B mScr (le_max_left _ _) (le_max_right _ _) L.emitOp c) d
      (μ.map (mixedEmb B mScr M Lc Lf w y0.mem))
      (((L.K + L.nScr : ℕ) : ℝ≥0∞) * T + ((B.buildTime Lc Lf + mScr : ℕ) : ℝ≥0∞)) := by
    dsimp only [mixedCompiled]
    exact (hpre.seq
      (μ₂ := fun _ => μ.map (mixedEmb B mScr M Lc Lf w y0.mem))
      (T₂ := fun _ => ((L.K + L.nScr : ℕ) : ℝ≥0∞) * T)
      fun z hz => by
        rw [PMF.mem_support_pure_iff] at hz
        rcases hz with rfl
        exact hcd).congr_dist (PMF.pure_bind y0 _)
          (by simp only [PMF.pure_apply, ite_mul, one_mul, zero_mul, tsum_ite_eq, add_comm, le_rfl])
  exact ⟨μ.map (mixedEmb B mScr M Lc Lf w y0.mem), hseq,
    pmf_map_projMixed_eq_self B mScr M Lc Lf w y0.mem fun y hy => (hsup y hy).2,
    fun y hy => (hsup y hy).2⟩

/-- Distributional `n`-free Four-Russians elimination theorem (handles `loop_geometric`) in
Layout B (`tabBase = M`), under an invariant `Inv` guaranteeing `o.BoundedAccess M`. -/
theorem elimMixed_execCodeDist (F : MixedOpFamily) {r : ℕ}
    (c : Code (F.toBasis .standard none none) r) {ε : ℝ} (hε : 0 < ε) :
    ∃ (rAux aMax cMax wMin K C : ℕ) (extra build : ℕ → ℕ → ℕ)
      (compiled : Code .standard (r + (4 + rAux))),
      (¬c.ReadsWidth → ¬compiled.ReadsWidth) ∧ cMax + 1 ≤ wMin ∧
      (∀ Lc Lf,
        ((extra Lc Lf : ℕ) : ℝ) ≤ (C : ℝ) * ((2 : ℝ) ^ ((cMax + 1) * Lc) + (2 : ℝ) ^ (ε * Lf)) ∧
        ((build Lc Lf : ℕ) : ℝ) ≤ (C : ℝ) * ((2 : ℝ) ^ ((cMax + 1) * Lc) + (2 : ℝ) ^ (ε * Lf))) ∧
      ∀ (Inv : Data r → Prop) {w Lc Lf M : ℕ} {x : Data r} {d : Data (r + (4 + rAux))}
        {μ : PMF (Data r)} {T : ℝ≥0∞},
        max (aMax * Lf) wMin ≤ w → Fits w (M + extra Lc Lf) → d.Bounded w →
        (∀ i : Fin r, d.regs (Fin.castAdd (4 + rAux) i) = x.regs i) →
        d.regs ⟨r, by omega⟩ = Lc → d.regs ⟨r + 1, by omega⟩ = Lf →
        d.regs ⟨r + 2, by omega⟩ = M → d.regs ⟨r + 3, by omega⟩ = w →
        (∀ a < M, d.mem a = x.mem a) → (∀ a, M ≤ a → d.mem a = 0) →
        (∀ a, M ≤ a → x.mem a = 0) →
        Inv x →
        (∀ z dst src v, Inv z → v ≤ z.regs src → Inv (z.set dst v)) →
        ∀ (opOk : Op (F.toBasis .standard (some Lc) (some Lf)) r → Prop),
          Code.AllOps opOk (capMixedCode Lc Lf c) →
          (∀ o, opOk o → ∀ z y, Inv z → o.eval w z = some y → o.BoundedAccess M z ∧ Inv y) →
          ExecCodeDist w (capMixedCode Lc Lf c) x μ T →
          ∃ μ', ExecCodeDist w compiled d μ' ((K : ℝ≥0∞) * T + (build Lc Lf : ℝ≥0∞)) ∧
            (μ'.map (projMixed M)) = μ ∧
            ∀ y ∈ μ.support, y.Bounded w ∧ ∀ a, M ≤ a → y.mem a = 0 := by
  obtain ⟨L⟩ := F.exists_lowering StorageBackend.wordAligned hε
  obtain ⟨rAux, wMin, K', C, extra, build, compiled, hnw', hwMin, hbd, hrun⟩ :=
    elimMixed_execCodeDist_of_lowering F c L
  exact ⟨rAux, L.aMax, L.cMax, wMin, K', C, extra, build, compiled, hnw', hwMin, hbd, hrun⟩


/-! ## §3. Flat `Program`, Decision, & Randomized-Flat Endpoints -/

/-- Register embedding lifting `r + 4` parameter-setup registers into `r + (4 + rAux)`. -/
@[expose] def liftParamsReg (r rAux : ℕ) (i : Fin (r + 4)) : Fin (r + (4 + rAux)) :=
  Fin.castLE (by omega) i

@[local grind =]
private theorem liftParamsReg_val (r rAux : ℕ) (i : Fin (r + 4)) :
    (liftParamsReg r rAux i).val = i.val := rfl

private theorem liftParamsReg_inj (r rAux : ℕ) :
    Function.Injective (liftParamsReg r rAux) :=
  Fin.castLE_injective (by omega)

/-- Post-state invariants after lifting `y0 : Data (r + 4)` along `liftParamsReg r rAux` over
`.init input` and writing the machine word width `w` into register `r + 3`. -/
theorem liftParamsReg_width_post {r rAux w Lc Lf M : ℕ} {input : List ℕ}
    {y0 : Data (r + 4)}
    (hbd1 : (y0.extend (liftParamsReg r rAux) (.init input)).Bounded w)
    (hp_mem : y0.mem = (Data.init input : Data (r + 4)).mem)
    (hp_regs : ∀ i : Fin r, y0.regs (Fin.castAdd 4 i) = 0)
    (hp_lc : y0.regs ⟨r, by omega⟩ = Lc) (hp_lf : y0.regs ⟨r + 1, by omega⟩ = Lf)
    (hp_m : y0.regs ⟨r + 2, by omega⟩ = M) :
    let d := (y0.extend (liftParamsReg r rAux) (.init input)).set ⟨r + 3, by omega⟩ w
    d.Bounded w ∧
    (∀ i : Fin r, d.regs (Fin.castAdd (4 + rAux) i) = 0) ∧
    d.regs ⟨r, by omega⟩ = Lc ∧ d.regs ⟨r + 1, by omega⟩ = Lf ∧
    d.regs ⟨r + 2, by omega⟩ = M ∧ d.regs ⟨r + 3, by omega⟩ = w ∧
    d.mem = (Data.init input : Data r).mem := by
  let d1 := y0.extend (liftParamsReg r rAux) (.init input)
  let d := d1.set ⟨r + 3, by omega⟩ w
  have hex_lt : ∀ i : Fin (r + 4), i.val ≠ r + 3 →
      d.regs (liftParamsReg r rAux i) = y0.regs i := fun i hne => by
    have h1 : d1.regs (liftParamsReg r rAux i) = y0.regs i :=
      (liftParamsReg_inj r rAux).extend_apply y0.regs _ i
    grind
  refine ⟨⟨fun reg => by
      have := hbd1.1 reg
      have : Fits w w := Nat.lt_two_pow_self
      grind, hbd1.2⟩,
    fun i => (hex_lt (Fin.castAdd 4 i) (by grind)).trans (hp_regs i),
    (hex_lt ⟨r, by omega⟩ (by grind)).trans hp_lc,
    (hex_lt ⟨r + 1, by omega⟩ (by grind)).trans hp_lf,
    (hex_lt ⟨r + 2, by omega⟩ (by grind)).trans hp_m, by grind, hp_mem⟩

private theorem paramsPrefix_execWithin {r rAux : ℕ}
    (paramsCode : Code .standard (r + 4)) {w : ℕ} {input : List ℕ}
    {y0 : Data (r + 4)} {Tp Lc Lf M : ℕ}
    (hfit : InputFits w input)
    (hp : ExecWithin w paramsCode (.init input) y0 Tp)
    (hp_mem : y0.mem = (Data.init input : Data (r + 4)).mem)
    (hp_regs : ∀ i : Fin r, y0.regs (Fin.castAdd 4 i) = 0)
    (hp_lc : y0.regs ⟨r, by omega⟩ = Lc) (hp_lf : y0.regs ⟨r + 1, by omega⟩ = Lf)
    (hp_m : y0.regs ⟨r + 2, by omega⟩ = M) :
    ∃ d : Data (r + (4 + rAux)),
      ExecWithin w (.seq (paramsCode.rename (liftParamsReg r rAux))
          (.op (.alu .width ⟨r + 3, by omega⟩ Fin.elim0)))
        (.init input) d (Tp + 1) ∧
      d.Bounded w ∧
      (∀ i : Fin r, d.regs (Fin.castAdd (4 + rAux) i) = 0) ∧
      d.regs ⟨r, by omega⟩ = Lc ∧ d.regs ⟨r + 1, by omega⟩ = Lf ∧
      d.regs ⟨r + 2, by omega⟩ = M ∧ d.regs ⟨r + 3, by omega⟩ = w ∧
      d.mem = (Data.init input : Data r).mem := by
  have hcom : ((Data.init input : Data (r + (4 + rAux))).comap (liftParamsReg r rAux)) =
      (.init input : Data (r + 4)) := by
    refine Data.ext (funext fun _ => rfl) rfl
  have hp' : ExecWithin w (paramsCode.rename (liftParamsReg r rAux)) (.init input)
      (y0.extend (liftParamsReg r rAux) (.init input)) Tp := by
    simpa only [hcom] using hp.rename (f := liftParamsReg r rAux) (liftParamsReg_inj r rAux)
  let d1 := y0.extend (liftParamsReg r rAux) (.init input)
  have hw_step : ExecWithin (B := .standard) w (.op (.alu .width ⟨r + 3, by omega⟩ Fin.elim0))
      d1 (d1.set ⟨r + 3, by omega⟩ w) 1 := by
    refine ⟨1, le_rfl, .op ?_⟩
    simp only [Op.eval, StandardOp.eval, Bind.bind, Option.bind, Data.put, fits_iff,
      Nat.lt_two_pow_self, ↓reduceIte]
  exact ⟨_, hp'.seq hw_step,
    liftParamsReg_width_post (hp'.bounded (Data.Bounded.init hfit)) hp_mem hp_regs hp_lc hp_lf
      hp_m⟩

/-- Parameter-prefix initialization supplying memory agreement below `M` and zeroing above
`M` when `input.length + 1 ≤ M`. -/
theorem paramsPrefix_init_execWithin {r rAux : ℕ}
    (paramsCode : Code .standard (r + 4)) {w M Tp Lc Lf : ℕ} {input : List ℕ}
    {y0 : Data (r + 4)} (hfit : InputFits w input) (hlen : input.length + 1 ≤ M)
    (hp : ExecWithin w paramsCode (.init input) y0 Tp)
    (hp_mem : y0.mem = (Data.init input : Data (r + 4)).mem)
    (hp_regs : ∀ i : Fin r, y0.regs (Fin.castAdd 4 i) = 0)
    (hp_lc : y0.regs ⟨r, by omega⟩ = Lc) (hp_lf : y0.regs ⟨r + 1, by omega⟩ = Lf)
    (hp_m : y0.regs ⟨r + 2, by omega⟩ = M) :
    ∃ d : Data (r + (4 + rAux)),
      ExecWithin w (.seq (paramsCode.rename (liftParamsReg r rAux))
          (.op (.alu .width ⟨r + 3, by omega⟩ Fin.elim0)))
        (.init input) d (Tp + 1) ∧
      d.Bounded w ∧
      (∀ i : Fin r, d.regs (Fin.castAdd (4 + rAux) i) = 0) ∧
      d.regs ⟨r, by omega⟩ = Lc ∧ d.regs ⟨r + 1, by omega⟩ = Lf ∧
      d.regs ⟨r + 2, by omega⟩ = M ∧ d.regs ⟨r + 3, by omega⟩ = w ∧
      (∀ addr < M, d.mem addr = (Data.init input : Data r).mem addr) ∧
      (∀ addr, M ≤ addr → d.mem addr = 0) ∧
      (∀ addr, M ≤ addr → (Data.init input : Data r).mem addr = 0) := by
  obtain ⟨d, hd, hdbd, hdr, hdlc, hdlf, hdm, hdw, hdmem⟩ :=
    paramsPrefix_execWithin (rAux := rAux) paramsCode hfit hp hp_mem hp_regs hp_lc hp_lf hp_m
  have hge_init : ∀ addr, M ≤ addr → (Data.init input : Data r).mem addr = 0 :=
    fun _ haddr => Data.init_mem_of_length_lt (by omega)
  exact ⟨d, hd, hdbd, hdr, hdlc, hdlf, hdm, hdw, fun addr _ => by rw [hdmem],
    fun addr ha => hdmem ▸ hge_init addr ha, hge_init⟩

/-- Compile a `MixedOpFamily` code paired with a parameter-setup gadget `paramsCode` (computing
`(Lc, Lf, M)` in registers `r, r + 1, r + 2` while preserving `Data.init`) into one fixed
`Program .standard`. -/
theorem elimMixed_computesInTime {α : Type*} (F : MixedOpFamily) {r : ℕ}
    (c : Code (F.toBasis .standard none none) r) (out : Fin r)
    (paramsCode : Code .standard (r + 4))
    {encode : ℕ → α → List ℕ} {allowed : α → ℕ → Prop} {f : α → ℕ}
    {Lc Lf M time Tp : α → ℕ → ℕ} {ε : ℝ} (hε : 0 < ε)
    (hspec : ∀ a w, allowed a w → InputFits w (encode w a) →
      (∃ y0, ExecWithin w paramsCode (.init (encode w a)) y0 (Tp a w) ∧
        y0.mem = (Data.init (encode w a) : Data (r + 4)).mem ∧
        (∀ i : Fin r, y0.regs (Fin.castAdd 4 i) = 0) ∧
        y0.regs ⟨r, by omega⟩ = Lc a w ∧ y0.regs ⟨r + 1, by omega⟩ = Lf a w ∧
        y0.regs ⟨r + 2, by omega⟩ = M a w) ∧
      ∃ y, ExecBounded w (M a w) (capMixedCode (Lc a w) (Lf a w) c)
          (.init (encode w a)) y (time a w) ∧ y.regs out = f a) :
    ∃ (rTot aMax cMax wMin K C : ℕ) (extra build : ℕ → ℕ → ℕ)
      (p : Program .standard rTot),
      cMax + 1 ≤ wMin ∧
      (∀ lc lf,
        ((extra lc lf : ℕ) : ℝ) ≤ (C : ℝ) * ((2 : ℝ) ^ ((cMax + 1) * lc) + (2 : ℝ) ^ (ε * lf)) ∧
        ((build lc lf : ℕ) : ℝ) ≤ (C : ℝ) * ((2 : ℝ) ^ ((cMax + 1) * lc) + (2 : ℝ) ^ (ε * lf))) ∧
      p.ComputesInTime encode (fun a w => Tp a w + K * time a w + build (Lc a w) (Lf a w) + 2)
        (fun a w => allowed a w ∧ max (aMax * Lf a w) wMin ≤ w ∧
          (encode w a).length + 1 ≤ M a w ∧ Fits w (M a w + extra (Lc a w) (Lf a w))) f := by
  obtain ⟨rAux, aMax, cMax, wMin, K, C, extra, build, compiled, _, hwMin, hbd, hrun⟩ :=
    elimMixed_execBounded F c hε
  let fullCode : Code .standard (r + (4 + rAux)) :=
    .seq (.seq (paramsCode.rename (liftParamsReg r rAux))
        (.op (.alu .width ⟨r + 3, by omega⟩ Fin.elim0)))
      compiled
  refine ⟨r + (4 + rAux), aMax, cMax, wMin, K, C, extra, build,
    fullCode.program (Fin.castAdd (4 + rAux) out), hwMin, hbd, ?_⟩
  refine Code.computesInTime_program fullCode (Fin.castAdd (4 + rAux) out)
    fun a w ⟨ha, haw, hlen, hfit⟩ hi => ?_
  obtain ⟨⟨y0, hp, hpm, hpr, hplc, hplf, hpmv⟩, ⟨y, hy, hyo⟩⟩ := hspec a w ha hi
  obtain ⟨d, hd, hdbd, hdr, hdlc, hdlf, hdm, hdw, hd_lt, hd_ge, _⟩ :=
    paramsPrefix_init_execWithin (rAux := rAux) paramsCode hi hlen hp hpm hpr hplc hplf hpmv
  obtain ⟨y', hy', hy'r, _⟩ := hrun haw hfit hdbd hdr hdlc hdlf hdm hdw hd_lt hd_ge hy
  refine ⟨y', (hd.seq hy'.toExecWithin).mono (by omega), ?_⟩
  rw [hy'r, hyo]

/-- Uniform fixed-program computability over `Basis.standard` via `elimMixed_computesInTime`. -/
theorem elimMixed_uniformComputableInTime {α : Type*} (F : MixedOpFamily) {r : ℕ}
    (c : Code (F.toBasis .standard none none) r) (out : Fin r)
    (paramsCode : Code .standard (r + 4))
    {encode : ℕ → α → List ℕ} {allowed : α → ℕ → Prop} {f : α → ℕ}
    {Lc Lf M time Tp : α → ℕ → ℕ} {ε : ℝ} (hε : 0 < ε)
    (hspec : ∀ a w, allowed a w → InputFits w (encode w a) →
      (∃ y0, ExecWithin w paramsCode (.init (encode w a)) y0 (Tp a w) ∧
        y0.mem = (Data.init (encode w a) : Data (r + 4)).mem ∧
        (∀ i : Fin r, y0.regs (Fin.castAdd 4 i) = 0) ∧
        y0.regs ⟨r, by omega⟩ = Lc a w ∧ y0.regs ⟨r + 1, by omega⟩ = Lf a w ∧
        y0.regs ⟨r + 2, by omega⟩ = M a w) ∧
      ∃ y, ExecBounded w (M a w) (capMixedCode (Lc a w) (Lf a w) c)
          (.init (encode w a)) y (time a w) ∧ y.regs out = f a) :
    ∃ (aMax cMax wMin K C : ℕ) (extra build : ℕ → ℕ → ℕ),
      cMax + 1 ≤ wMin ∧
      (∀ lc lf,
        ((extra lc lf : ℕ) : ℝ) ≤ (C : ℝ) * ((2 : ℝ) ^ ((cMax + 1) * lc) + (2 : ℝ) ^ (ε * lf)) ∧
        ((build lc lf : ℕ) : ℝ) ≤ (C : ℝ) * ((2 : ℝ) ^ ((cMax + 1) * lc) + (2 : ℝ) ^ (ε * lf))) ∧
      (InputAdmissible encode (fun a w => allowed a w ∧ max (aMax * Lf a w) wMin ≤ w ∧
          (encode w a).length + 1 ≤ M a w ∧ Fits w (M a w + extra (Lc a w) (Lf a w))) →
        UniformComputableInTime .standard f encode
          (fun a w => Tp a w + K * time a w + build (Lc a w) (Lf a w) + 2)
          (fun a w => allowed a w ∧ max (aMax * Lf a w) wMin ≤ w ∧
            (encode w a).length + 1 ≤ M a w ∧ Fits w (M a w + extra (Lc a w) (Lf a w)))) := by
  obtain ⟨rTot, aMax, cMax, wMin, K, C, extra, build, p, hwMin, hbd, hp⟩ :=
    elimMixed_computesInTime F c out paramsCode hε hspec
  exact ⟨aMax, cMax, wMin, K, C, extra, build, hwMin, hbd,
    fun hadmit => ⟨rTot, p, hp, hadmit⟩⟩

/-- Uniform decision procedure lowering onto `Basis.standard`. -/
theorem elimMixed_uniformDecidableInTime {α : Type*} (F : MixedOpFamily) {r : ℕ}
    (c : Code (F.toBasis .standard none none) r) (out : Fin r)
    (paramsCode : Code .standard (r + 4))
    {encode : ℕ → α → List ℕ} {A : Set α} {allowed : α → ℕ → Prop}
    {Lc Lf M time Tp : α → ℕ → ℕ} {ε : ℝ} (hε : 0 < ε)
    (hspec : ∀ a w, allowed a w → InputFits w (encode w a) →
      (∃ y0, ExecWithin w paramsCode (.init (encode w a)) y0 (Tp a w) ∧
        y0.mem = (Data.init (encode w a) : Data (r + 4)).mem ∧
        (∀ i : Fin r, y0.regs (Fin.castAdd 4 i) = 0) ∧
        y0.regs ⟨r, by omega⟩ = Lc a w ∧ y0.regs ⟨r + 1, by omega⟩ = Lf a w ∧
        y0.regs ⟨r + 2, by omega⟩ = M a w) ∧
      ∃ y, ExecBounded w (M a w) (capMixedCode (Lc a w) (Lf a w) c)
          (.init (encode w a)) y (time a w) ∧ y.regs out ≤ 1 ∧ (y.regs out = 1 ↔ a ∈ A)) :
    ∃ (aMax cMax wMin K C : ℕ) (extra build : ℕ → ℕ → ℕ),
      cMax + 1 ≤ wMin ∧
      (∀ lc lf,
        ((extra lc lf : ℕ) : ℝ) ≤ (C : ℝ) * ((2 : ℝ) ^ ((cMax + 1) * lc) + (2 : ℝ) ^ (ε * lf)) ∧
        ((build lc lf : ℕ) : ℝ) ≤ (C : ℝ) * ((2 : ℝ) ^ ((cMax + 1) * lc) + (2 : ℝ) ^ (ε * lf))) ∧
      (InputAdmissible encode (fun a w => allowed a w ∧ max (aMax * Lf a w) wMin ≤ w ∧
          (encode w a).length + 1 ≤ M a w ∧ Fits w (M a w + extra (Lc a w) (Lf a w))) →
        UniformDecidableInTime .standard A encode
          (fun a w => Tp a w + K * time a w + build (Lc a w) (Lf a w) + 2)
          (fun a w => allowed a w ∧ max (aMax * Lf a w) wMin ≤ w ∧
            (encode w a).length + 1 ≤ M a w ∧ Fits w (M a w + extra (Lc a w) (Lf a w)))) := by
  obtain ⟨rAux, aMax, cMax, wMin, K, C, extra, build, compiled, _, hwMin, hbd, hrun⟩ :=
    elimMixed_execBounded F c hε
  let fullCode : Code .standard (r + (4 + rAux)) :=
    .seq (.seq (paramsCode.rename (liftParamsReg r rAux))
        (.op (.alu .width ⟨r + 3, by omega⟩ Fin.elim0)))
      compiled
  refine ⟨aMax, cMax, wMin, K, C, extra, build, hwMin, hbd, fun hadmit => ?_⟩
  refine UniformDecidableInTime.of_code fullCode (Fin.castAdd (4 + rAux) out) hadmit ?_
  rintro a w ⟨ha, haw, hlen, hfit⟩ hi
  obtain ⟨⟨y0, hp, hpm, hpr, hplc, hplf, hpmv⟩, ⟨y, hy, hy1, hyiff⟩⟩ := hspec a w ha hi
  obtain ⟨d, hd, hdbd, hdr, hdlc, hdlf, hdm, hdw, hd_lt, hd_ge, _⟩ :=
    paramsPrefix_init_execWithin (rAux := rAux) paramsCode hi hlen hp hpm hpr hplc hplf hpmv
  obtain ⟨y', hy', hy'r, _⟩ := hrun haw hfit hdbd hdr hdlc hdlf hdm hdw hd_lt hd_ge hy
  exact ⟨y', (hd.seq hy'.toExecWithin).mono (by omega), hy'r out ▸ hy1, by
    rw [hy'r]
    exact hyiff⟩

/-- Randomized flat-program lowering via `ExecCodeDist.program_halts`, preserving expected time,
fault-freedom, almost-sure halting, and output probabilities. -/
theorem elimMixed_program_halts (F : MixedOpFamily) {r : ℕ}
    (c : Code (F.toBasis .standard none none) r) (out : Fin r)
    (paramsCode : Code .standard (r + 4)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (rAux aMax cMax wMin K C : ℕ) (extra build : ℕ → ℕ → ℕ)
      (prog : Program .standard (r + (4 + rAux))),
      cMax + 1 ≤ wMin ∧
      (∀ lc lf,
        ((extra lc lf : ℕ) : ℝ) ≤ (C : ℝ) * ((2 : ℝ) ^ ((cMax + 1) * lc) + (2 : ℝ) ^ (ε * lf)) ∧
        ((build lc lf : ℕ) : ℝ) ≤ (C : ℝ) * ((2 : ℝ) ^ ((cMax + 1) * lc) + (2 : ℝ) ^ (ε * lf))) ∧
      ∀ (Inv : Data r → Prop) {w Lc Lf M Tp : ℕ} {input : List ℕ} {y0 : Data (r + 4)}
        {μ : PMF (Data r)} {T : ℝ≥0∞},
        max (aMax * Lf) wMin ≤ w →
        input.length + 1 ≤ M → Fits w (M + extra Lc Lf) → InputFits w input →
        ExecWithin w paramsCode (.init input) y0 Tp →
        y0.mem = (Data.init input : Data (r + 4)).mem →
        (∀ i : Fin r, y0.regs (Fin.castAdd 4 i) = 0) →
        y0.regs ⟨r, by omega⟩ = Lc → y0.regs ⟨r + 1, by omega⟩ = Lf →
        y0.regs ⟨r + 2, by omega⟩ = M →
        Inv (.init input) →
        (∀ z dst src v, Inv z → v ≤ z.regs src → Inv (z.set dst v)) →
        ∀ (opOk : Op (F.toBasis .standard (some Lc) (some Lf)) r → Prop),
          Code.AllOps opOk (capMixedCode Lc Lf c) →
          (∀ o, opOk o → ∀ z y, Inv z → o.eval w z = some y → o.BoundedAccess M z ∧ Inv y) →
          ExecCodeDist w (capMixedCode Lc Lf c) (.init input) μ T →
        ∃ μ' : PMF (Data (r + (4 + rAux))),
          (μ'.map (projMixed M)) = μ ∧
          expectedTime w prog ⟨0, .init input⟩ ≤
            (Tp + 1 : ℝ≥0∞) + (K : ℝ≥0∞) * T + (build Lc Lf : ℝ≥0∞) + 1 ∧
          RandFaultFree w prog ⟨0, .init input⟩ ∧
          (T ≠ ⊤ → AlmostSurelyHalts w prog ⟨0, .init input⟩) ∧
          ∀ y, μ' y ≤ ⨆ T_hor : ℕ,
            evalRand w prog T_hor ⟨0, .init input⟩
              (.halted (y.regs (Fin.castAdd (4 + rAux) out)) y) := by
  obtain ⟨rAux, aMax, cMax, wMin, K, C, extra, build, compiled, _, hwMin, hbd, hdist⟩ :=
    elimMixed_execCodeDist F c hε
  let fullCode : Code .standard (r + (4 + rAux)) :=
    .seq (.seq (paramsCode.rename (liftParamsReg r rAux))
        (.op (.alu .width ⟨r + 3, by omega⟩ Fin.elim0)))
      compiled
  refine ⟨rAux, aMax, cMax, wMin, K, C, extra, build,
    fullCode.program (Fin.castAdd (4 + rAux) out), hwMin, hbd, ?_⟩
  intro Inv w Lc Lf M Tp input y0 μ T haw hlen hfit hif hp hpm hpr hplc hplf hpmv
    hInv0 hInv_s opOk hCode hInv_o hcd
  obtain ⟨d, hd, hdbd, hdr, hdlc, hdlf, hdm, hdw, hd_lt, hd_ge, hge_init⟩ :=
    paramsPrefix_init_execWithin (rAux := rAux) paramsCode hif hlen hp hpm hpr hplc hplf hpmv
  obtain ⟨μ', hμ', hpmf, _⟩ := hdist Inv haw hfit hdbd hdr hdlc hdlf
    hdm hdw hd_lt hd_ge hge_init hInv0 hInv_s opOk hCode hInv_o hcd
  have hfull : ExecCodeDist w fullCode (.init input) μ'
      ((Tp + 1 : ℕ) + ((K : ℝ≥0∞) * T + (build Lc Lf : ℝ≥0∞))) :=
    ((ExecCodeDist.of_execWithin hd).seq
      (μ₂ := fun _ => μ') (T₂ := fun _ => (K : ℝ≥0∞) * T + (build Lc Lf : ℝ≥0∞))
      fun z hz => by
        simp only [PMF.support_pure, Set.mem_singleton_iff] at hz
        subst hz
        exact hμ').congr_dist (PMF.pure_bind d _)
          (by simp only [PMF.pure_apply, ite_mul, one_mul, zero_mul, tsum_ite_eq, le_rfl])
  obtain ⟨htime, hff, hash, heval⟩ := hfull.program_halts (Fin.castAdd (4 + rAux) out)
  refine ⟨μ', hpmf, ?_, hff, fun hT => hash ?_, heval⟩
  · simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using htime
  · exact ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top _,
      ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hT,
        ENNReal.natCast_ne_top _⟩⟩

end Cslib.WordRAM.FourRussians
