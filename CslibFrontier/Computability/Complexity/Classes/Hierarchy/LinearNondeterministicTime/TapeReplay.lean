/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Hierarchy.LinearNondeterministicTime.FrameCheck
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
import CslibFrontier.Computability.Machines.Turing.MultiTape.WordTape
import CslibFrontier.Foundations.Data.List.Counting
import CslibFrontier.Foundations.Data.List.FixedWidth
import CslibFrontier.Tactic.EncLen

/-!
# Linear-time 1-work-tape replay checkers for work tapes and the input tape

Constructs native 1-work-tape Turing machines (`OneWorkTape.Seg`) that verify a stream of
single-tape operations in linear time with zero `log T` factor:

1. **Work-tape replay (`simWorkTape_inO`):** strips framing from `encList encWorkOp ops` into a
   flat 6-bit stream of `(expectedRead, writeAct, headMove)` records and replays them directly on
   a single work tape in `O(|ops|)` time.
2. **Input-tape replay (`simInTape_inO`):** strips framing from `encList encInOp ops` into a flat
   4-bit stream of `(expectedRead, inputMove)` records, copies the read-only input word `raw` onto
   work-tape cells `1 .. |raw|`, and replays `ops` while tracking the left sentinel with a 1-bit
   control flag in `O(|raw| + |ops|)` time.

## Main definitions

* `Cslib.Complexity.LinearNTIME.applyWorkWrite`: applies an optional write action at a head
  position.
* `Cslib.Complexity.LinearNTIME.WorkOp`, `Cslib.Complexity.LinearNTIME.encWorkOp`,
  `Cslib.Complexity.LinearNTIME.simWorkTape`: work-tape operation record, 6-bit encoding, and
  reference semantics.
* `Cslib.Complexity.LinearNTIME.InOp`, `Cslib.Complexity.LinearNTIME.encInOp`,
  `Cslib.Complexity.LinearNTIME.simInTape`, `Cslib.Complexity.LinearNTIME.nextInPos`: input-tape
  operation record, 4-bit encoding, reference semantics, and one-step head update.

## Main results

* `Cslib.Complexity.LinearNTIME.simWorkTape_inO`: linear-time `ComputableInOWithOutput` certificate
  for
  work-tape replay.
* `Cslib.Complexity.LinearNTIME.simInTape_inO`: linear-time `ComputableInOWithOutput` certificate
  for
  input-tape replay.

## Implementation notes

Each checker converts its delimited list of operations into an unframed fixed-width stream via
`stripFrames_inO` before invoking the native 1-work-tape machine. On the input tape, `raw` is
copied to positive cells `1 .. |raw|` with blank sentinels at `0` and `|raw| + 1`; a 1-bit state
flag `atLeft` distinguishes the left sentinel `0` from the right sentinel `|raw| + 1` so rightward
movement off `0` advances to cell `1` while rightward movement at `|raw| + 1` stays clamped.
-/

public section

open Cslib.ForMathlib.List (flatMap_injective_of_forall_length_eq)

namespace Cslib.Complexity.LinearNTIME

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.OneWorkTape
open _root_.Turing.MultiTapeTM.Encodings

/-! ### Fixed-width flat list encoding -/

/-- Fixed-width flat list encoding `xs ↦ xs.flatMap encA`, injective whenever every codeword has
constant positive length `w`. -/
private def encFlatList {α : Type} (encA : α ↪ List Bool) (w : ℕ) (hw : 0 < w)
    (hlen : ∀ a, (encA a).length = w) : List α ↪ List Bool :=
  ⟨fun xs => xs.flatMap fun a => encA a,
    flatMap_injective_of_forall_length_eq hw hlen encA.injective⟩

private lemma length_encFlatList {α : Type} (encA : α ↪ List Bool) (w : ℕ) (hw : 0 < w)
    (hlen : ∀ a, (encA a).length = w) (xs : List α) :
    (encFlatList encA w hw hlen xs).length = w * xs.length :=
  (List.length_flatMap_of_forall_length_eq fun a _ => hlen a).trans (Nat.mul_comm _ _)

/-! ### Work-tape operation stream and linear 1-work-tape replay checker -/

/-- Apply an optional write action `wrt` to `tape` at head position `h`. -/
@[expose] def applyWorkWrite (tape : ℤ → Option Bool) (h : ℤ) :
    Option (Option Bool) → (ℤ → Option Bool)
  | none => tape
  | some v => Function.update tape h v

/-- One step's action on a single work tape. -/
structure WorkOp where
  /-- Expected symbol under the work-tape head before writing. -/
  exp : Option Bool
  /-- Optional write action (`none` leaves the cell unchanged; `some v` writes `v`). -/
  wrt : Option (Option Bool)
  /-- Head movement direction (`-1`, `0`, or `+1`). -/
  mov : SignType
  deriving DecidableEq

/-- Fixed 6-bit serialization of a `WorkOp`. -/
@[expose] def encWorkOpFun (op : WorkOp) : List Bool :=
  encOptBool op.exp ++ encOptOptBool op.wrt ++ encSign2 op.mov

private lemma encWorkOpFun_len (op : WorkOp) : (encWorkOpFun op).length = 6 := by
  rcases op with ⟨e, w, m⟩
  rcases e with _ | (_ | _) <;> rcases w with _ | (_ | (_ | _)) <;> cases m <;> rfl

/-- Injectivity of `encWorkOpFun`. -/
lemma encWorkOpFun_inj : Function.Injective encWorkOpFun := by
  rintro ⟨e1, w1, m1⟩ ⟨e2, w2, m2⟩ h
  simp only [encWorkOpFun, List.append_assoc] at h
  obtain ⟨h1, h23⟩ := List.append_inj h (by cases e1 <;> cases e2 <;> rfl)
  obtain ⟨h2, h3⟩ := List.append_inj h23
    (by rcases w1 with _ | _ | (_ | _) <;> rcases w2 with _ | _ | (_ | _) <;> rfl)
  rw [encOptBool_inj h1, encOptOptBool_inj h2, encSign2_inj h3]

/-- Fixed 6-bit embedding of `WorkOp` into `List Bool`. -/
@[expose] def encWorkOp : WorkOp ↪ List Bool := ⟨encWorkOpFun, encWorkOpFun_inj⟩

/-- Pure reference semantics for checking a sequence of `WorkOp`s on a single work tape. -/
@[expose] def simWorkTape : List WorkOp → (ℤ → Option Bool) → ℤ → Bool
  | [], _, _ => true
  | op :: rest, tape, h =>
    if tape h = op.exp then
      simWorkTape rest (applyWorkWrite tape h op.wrt) (h + (op.mov : ℤ))
    else false

/-! #### 1-work-tape TM verifying a flat 6-bit `WorkOp` stream in `O(|ops|)` time -/

private inductive WorkState
  | readExp0
  | readExp1 (isSome : Bool)
  | readWrt0
  | readWrt1 (b0 : Bool)
  | readMov0 (wrt : Option (Option Bool))
  | readMov1 (wrt : Option (Option Bool)) (b0 : Bool)
  deriving DecidableEq

private instance : Finite WorkState := by
  let g : WorkState → Unit ⊕ Bool ⊕ Unit ⊕ Bool ⊕ Option (Option Bool) ⊕
      (Option (Option Bool) × Bool) := fun
    | .readExp0 => .inl ()
    | .readExp1 b => .inr (.inl b)
    | .readWrt0 => .inr (.inr (.inl ()))
    | .readWrt1 b => .inr (.inr (.inr (.inl b)))
    | .readMov0 w => .inr (.inr (.inr (.inr (.inl w))))
    | .readMov1 w b => .inr (.inr (.inr (.inr (.inr (w, b)))))
  exact Finite.of_injective g fun a b h => by
    cases a <;> cases b <;> simp_all [g]

private def workAct (st : WorkState) (inp work : Option Bool) : Action 1 Bool WorkState :=
  match st, inp with
  | .readExp0, none => ⟨0, fun _ => (none, 0), some true, none⟩
  | .readExp0, some false =>
    if work = none then ⟨1, fun _ => (none, 0), none, some (.readExp1 false)⟩
    else ⟨0, fun _ => (none, 0), some false, none⟩
  | .readExp0, some true => ⟨1, fun _ => (none, 0), none, some (.readExp1 true)⟩
  | .readExp1 false, some _ => ⟨1, fun _ => (none, 0), none, some .readWrt0⟩
  | .readExp1 true, some e1 =>
    if work = some e1 then ⟨1, fun _ => (none, 0), none, some .readWrt0⟩
    else ⟨0, fun _ => (none, 0), some false, none⟩
  | .readWrt0, some w0 => ⟨1, fun _ => (none, 0), none, some (.readWrt1 w0)⟩
  | .readWrt1 w0, some w1 =>
    ⟨1, fun _ => (none, 0), none, some (.readMov0 (decodeWrt2 w0 w1))⟩
  | .readMov0 wrt, some m0 => ⟨1, fun _ => (none, 0), none, some (.readMov1 wrt m0)⟩
  | .readMov1 wrt m0, some m1 =>
    ⟨1, fun _ => (wrt, decodeMov2 m0 m1), none, some .readExp0⟩
  | _, none => ⟨0, fun _ => (none, 0), some false, none⟩

private def workTapeCheckTM : MultiTapeTM 1 Bool WorkState :=
  MultiTapeTM.ofTr .readExp0 fun st inp w => workAct st inp (w 0)

private lemma workTapeCheckTM_tr (st : WorkState) (inp work : Option Bool) :
    workTapeCheckTM.tr st inp (fun _ => work) = workAct st inp work :=
  tr_ofTr ..

private lemma seg_step_adv {Q : Type} {M : MultiTapeTM 1 Bool Q}
    {act : Q → Option Bool → Option Bool → Action 1 Bool Q}
    (htr : ∀ s i y, M.tr s i (fun _ => y) = act s i y)
    {w : List Bool} {S : Finset ℤ} (st : Q) (s' : Option Q)
    {pos pos' : ℕ} (tape : ℤ → Option Bool) {tape' : ℤ → Option Bool} {h h' : ℤ}
    {inp : Option Bool} (wrt : Option (Option Bool)) (dW : SignType)
    (hmem1 : h ∈ S) (hmem2 : h' ∈ S)
    (hin : inputAt w (min pos (w.length + 1)) = inp)
    (hact : act st inp (tape h) = ⟨1, fun _ => (wrt, dW), none, s'⟩)
    (hpos : pos + 1 = pos') (htape : applyWorkWrite tape h wrt = tape') (hh' : h + (dW : ℤ) = h') :
    Seg M S (cfgAt w (some st) pos tape h []) (cfgAt w s' pos' tape' h' []) 1 := by
  refine Seg.single hmem1 ?_ hmem2
  rw [step_cfgAt htr, hin, hact]
  subst hpos htape hh'
  cases wrt <;> exact cfgAt_congr min_moveInputPosNat_one rfl

private lemma seg_step_stay {Q : Type} {M : MultiTapeTM 1 Bool Q}
    {act : Q → Option Bool → Option Bool → Action 1 Bool Q}
    (htr : ∀ s i y, M.tr s i (fun _ => y) = act s i y)
    {w : List Bool} {S : Finset ℤ} (st : Q) (s' : Option Q)
    {pos : ℕ} (tape : ℤ → Option Bool) {tape' : ℤ → Option Bool} {h h' : ℤ}
    {inp : Option Bool} (wrt : Option (Option Bool)) (dW : SignType) (out : Option Bool)
    (hmem1 : h ∈ S) (hmem2 : h' ∈ S)
    (hin : inputAt w (min pos (w.length + 1)) = inp)
    (hact : act st inp (tape h) = ⟨0, fun _ => (wrt, dW), out, s'⟩)
    (htape : applyWorkWrite tape h wrt = tape') (hh' : h + (dW : ℤ) = h') :
    Seg M S (cfgAt w (some st) pos tape h []) (cfgAt w s' pos tape' h' out.toList) 1 := by
  refine Seg.single hmem1 ?_ hmem2
  rw [step_cfgAt htr, hin, hact]
  subst htape hh'
  cases wrt <;>
    · dsimp only [applyWorkWrite]
      rw [List.nil_append, moveInputPosNat_zero (Nat.min_le_right _ _)]
      exact cfgAt_congr (Nat.min_eq_left (Nat.min_le_right _ _)) rfl

private lemma seg_readExp_match {Q : Type} {M : MultiTapeTM 1 Bool Q}
    {act : Q → Option Bool → Option Bool → Action 1 Bool Q}
    (htr : ∀ s i y, M.tr s i (fun _ => y) = act s i y)
    {w : List Bool} {S : Finset ℤ} {s0 s1f s1t sNext : Q} {pos : ℕ}
    {tape : ℤ → Option Bool} {h : ℤ} {exp : Option Bool} {e0 e1 : Bool}
    (hmem : h ∈ S) (he_eq : encOptBool exp = [e0, e1])
    (hin0 : inputAt w (min pos (w.length + 1)) = some e0)
    (hin1 : inputAt w (min (pos + 1) (w.length + 1)) = some e1)
    (h0f : tape h = none → act s0 (some false) (tape h) = ⟨1, fun _ => (none, 0), none, some s1f⟩)
    (h1f : ∀ b, act s1f (some b) (tape h) = ⟨1, fun _ => (none, 0), none, some sNext⟩)
    (h0t : act s0 (some true) (tape h) = ⟨1, fun _ => (none, 0), none, some s1t⟩)
    (h1t : ∀ b, tape h = some b →
      act s1t (some b) (tape h) = ⟨1, fun _ => (none, 0), none, some sNext⟩)
    (hmatch : tape h = exp) :
    Seg M S (cfgAt w (some s0) pos tape h []) (cfgAt w (some sNext) (pos + 2) tape h []) 2 := by
  rcases exp with _ | b <;> simp only [encOptBool, List.cons.injEq, and_true] at he_eq <;>
    obtain ⟨rfl, rfl⟩ := he_eq
  · exact (seg_step_adv htr s0 (some s1f) tape none 0 hmem hmem hin0 (h0f hmatch) rfl rfl
      (by simp)).trans
      (seg_step_adv htr s1f (some sNext) tape none 0 hmem hmem hin1 (h1f false) rfl rfl (by simp))
  · exact (seg_step_adv htr s0 (some s1t) tape none 0 hmem hmem hin0 h0t rfl rfl (by simp)).trans
      (seg_step_adv htr s1t (some sNext) tape none 0 hmem hmem hin1 (h1t b hmatch) rfl rfl
        (by simp))

private lemma computableInTimeAndSpace_of_seg {α Q : Type} [Finite Q]
    (M : MultiTapeTM 1 Bool Q) (s0 : Q) (hstart : ∀ w, (M.initCfg w).state = some s0)
    {encIn : α ↪ List Bool} {f : α → Bool} {T S : α → ℕ}
    (hseg : ∀ a, ∃ (lo hi : ℤ) (p' : ℕ) (tape' : ℤ → Option Bool) (h' : ℤ),
      (Finset.Icc lo hi).card = S a ∧
      Seg M (Finset.Icc lo hi) (cfgAt (encIn a) (some s0) 1 (fun _ => none) 0 [])
        (cfgAt (encIn a) none p' tape' h' [f a]) (T a)) :
    ComputableInTimeAndSpace f encIn encBool T S := by
  refine ⟨1, Q, inferInstance, M, fun a => ?_⟩
  obtain ⟨lo, hi, p', tape', h', hcard, n, hn, hrun, hsp⟩ := hseg a
  have hinit : M.initCfg (encIn a) = cfgAt (encIn a) (some s0) 1 (fun _ => none) 0 [] :=
    Cfg.ext (hstart _) (Fin.ext (by simp [MultiTapeNTM.initCfg, Cfg.init, cfgAt])) rfl rfl rfl
  rw [← hinit] at hrun hsp
  have hhalt : (M.runFrom (M.initCfg (encIn a)) n).Halted := hrun ▸ rfl
  refine ⟨⟨n, hhalt, hrun ▸ rfl⟩,
    runsInTime_of_halted (by rwa [runFrom_eq_of_halt _ _ hn hhalt]),
    runsInSpace_of_halted hhalt ?_⟩
  simp only [MultiTapeNTM.RunPath.space, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton]
  exact (spaceUsedByTape_le_card _ hsp).trans_eq hcard

private lemma seg_workTapeCheck (w : List Bool) :
    ∀ (ops : List WorkOp) (pos : ℕ) (tape : ℤ → Option Bool) (h : ℤ),
      1 ≤ pos →
      w.drop (pos - 1) = ops.flatMap (fun op => encWorkOp op) →
      ∃ (p' : ℕ) (tape' : ℤ → Option Bool) (h' : ℤ),
        Seg workTapeCheckTM (Finset.Icc (h - ops.length) (h + ops.length))
          (cfgAt w (some .readExp0) pos tape h [])
          (cfgAt w none p' tape' h' [simWorkTape ops tape h])
          (6 * ops.length + 1) := by
  intro ops
  induction ops with
  | nil =>
    intro pos tape h _ hdrop
    have hmem : h ∈ Finset.Icc (h - (0 : ℕ)) (h + (0 : ℕ)) := by simp
    exact ⟨pos, tape, h, seg_step_stay workTapeCheckTM_tr .readExp0 none tape none 0 (some true)
      hmem hmem (inputAt_of_drop_nil (by simpa using hdrop)) rfl rfl (by simp)⟩
  | cons op rest ih =>
    intro pos tape h hpos hdrop
    simp only [List.flatMap_cons, List.length_cons] at hdrop ⊢
    rcases op with ⟨exp, wrt, mov⟩
    set S : Finset ℤ := Finset.Icc (h - (rest.length + 1 : ℕ)) (h + (rest.length + 1 : ℕ))
    have hmem_h : h ∈ S := Finset.mem_Icc.mpr (by omega)
    obtain ⟨e0, e1, he_eq⟩ : ∃ e0 e1, encOptBool exp = [e0, e1] := by
      rcases exp with _ | _ <;> exact ⟨_, _, rfl⟩
    obtain ⟨w0, w1, hw_eq, hdw⟩ :
        ∃ w0 w1, encOptOptBool wrt = [w0, w1] ∧ decodeWrt2 w0 w1 = wrt := by
      rcases wrt with _ | _ | (_ | _) <;> exact ⟨_, _, rfl, rfl⟩
    obtain ⟨m0, m1, hm_eq, hdm⟩ : ∃ m0 m1, encSign2 mov = [m0, m1] ∧ decodeMov2 m0 m1 = mov := by
      cases mov <;> exact ⟨_, _, rfl, rfl⟩
    rw [show encWorkOp ⟨exp, wrt, mov⟩ ++ rest.flatMap (fun op => encWorkOp op) =
        e0 :: e1 :: w0 :: w1 :: m0 :: m1 :: rest.flatMap (fun op => encWorkOp op) by
      simp [encWorkOp, encWorkOpFun, he_eq, hw_eq, hm_eq]] at hdrop
    obtain ⟨hin0, hd1⟩ := inputAt_of_drop (pos := pos) hpos hdrop
    obtain ⟨hin1, hd2⟩ := inputAt_of_drop (pos := pos + 1) (by omega) (by simpa using hd1)
    obtain ⟨hin2, hd3⟩ := inputAt_of_drop (pos := pos + 2) (by omega) (by simpa using hd2)
    obtain ⟨hin3, hd4⟩ := inputAt_of_drop (pos := pos + 3) (by omega) (by simpa using hd3)
    obtain ⟨hin4, hd5⟩ := inputAt_of_drop (pos := pos + 4) (by omega) (by simpa using hd4)
    obtain ⟨hin5, hd6⟩ := inputAt_of_drop (pos := pos + 5) (by omega) (by simpa using hd5)
    by_cases hmatch : tape h = exp
    · have hs01 := seg_readExp_match workTapeCheckTM_tr (s0 := .readExp0) (s1f := .readExp1 false)
        (s1t := .readExp1 true) (sNext := .readWrt0) hmem_h he_eq hin0 hin1
        (fun h0 => by simp [workAct, h0]) (fun _ => rfl) rfl
        (fun b hb => by simp [workAct, hb]) hmatch
      have hmov_abs : -1 ≤ (mov : ℤ) ∧ (mov : ℤ) ≤ 1 := by cases mov <;> decide
      have hmem_h1 : h + (mov : ℤ) ∈ S := Finset.mem_Icc.mpr (by omega)
      have hs2 := seg_step_adv workTapeCheckTM_tr .readWrt0 (some (.readWrt1 w0)) tape none 0
        hmem_h hmem_h hin2 rfl rfl rfl (by simp)
      have hs3 := seg_step_adv workTapeCheckTM_tr (.readWrt1 w0) (some (.readMov0 wrt)) tape none 0
        hmem_h hmem_h hin3 (by simp [workAct, hdw]) rfl rfl (by simp)
      have hs4 := seg_step_adv workTapeCheckTM_tr (.readMov0 wrt) (some (.readMov1 wrt m0)) tape
        none 0 hmem_h hmem_h hin4 rfl rfl rfl (by simp)
      have hs5 := seg_step_adv workTapeCheckTM_tr (.readMov1 wrt m0) (some .readExp0) tape wrt mov
        hmem_h hmem_h1 hin5 (by simp [workAct, hdm]) rfl rfl rfl
      obtain ⟨p', tape', h', n, hn, hrun, hsp⟩ :=
        ih (pos + 6) (applyWorkWrite tape h wrt) (h + mov) (by omega) (by simpa using hd6)
      have hrec : Seg workTapeCheckTM S _ _ (6 * rest.length + 1) :=
        ⟨n, hn, hrun, fun j hj => Finset.mem_Icc.mpr (by
          have hjm := Finset.mem_Icc.mp (hsp j hj)
          omega)⟩
      exact ⟨p', tape', h', by
        simpa only [simWorkTape, hmatch, ↓reduceIte] using
          (((((hs01.trans hs2).trans hs3).trans hs4).trans hs5).trans hrec).mono (by omega)⟩
    · obtain ⟨p', hseg⟩ := seg_readExp_mismatch workTapeCheckTM_tr (s0 := .readExp0)
        (s1 := .readExp1 true) (tape := tape) hmem_h he_eq hin0 hin1
        (fun h0 => by simp [workAct, ← h0, hmatch]) rfl
        (fun b hb => by simp [workAct, ← hb, hmatch])
      exact ⟨p', tape, h, by
        simpa only [simWorkTape, hmatch, ↓reduceIte] using hseg.mono (by omega)⟩

/-- Replaying a work-tape `WorkOp` stream from a blank tape is computable in linear time and
space `O(|ops|)`. -/
lemma simWorkTape_inO :
    ComputableInOWithOutput (fun ops : List WorkOp => simWorkTape ops (fun _ => none) 0)
      (encList encWorkOp) encBool
      (fun ops => (encList encWorkOp ops).length) (fun ops => (encList encWorkOp ops).length) := by
  let encFlat : List WorkOp ↪ List Bool := encFlatList encWorkOp 6 (by decide) encWorkOpFun_len
  have hflat_len (ops : List WorkOp) : (encFlat ops).length = 6 * ops.length :=
    length_encFlatList encWorkOp 6 (by decide) encWorkOpFun_len ops
  have hrun := computableInTimeAndSpace_of_seg workTapeCheckTM .readExp0 (fun _ => rfl)
    (encIn := encFlat) (f := fun ops => simWorkTape ops (fun _ => none) 0)
    (T := fun ops => 6 * ops.length + 1) (S := fun ops => 2 * ops.length + 1)
    fun ops =>
      let ⟨p', tape', h', hseg⟩ :=
        seg_workTapeCheck (encFlat ops) ops 1 (fun _ => none) 0 le_rfl rfl
      ⟨-(ops.length : ℤ), (ops.length : ℤ), p', tape', h', by grind [Int.card_Icc],
        by simpa only [zero_sub, zero_add] using hseg⟩
  have hflat_inO :
    ComputableInOWithOutput (fun ops : List WorkOp => simWorkTape ops (fun _ => none) 0)
      encFlat encBool (fun ops => (encFlat ops).length) (fun ops => (encFlat ops).length) :=
    ComputableInOWithOutput.of_bounds hrun 2
      (fun _ => by enc_len [hflat_len]) (fun _ => by enc_len [hflat_len]) (fun _ => by enc_len)
  exact (hflat_inO.comp_linear ((stripFrames_inO encWorkOp).of_enc_eq fun _ => rfl)).mono 2
    (fun _ => by omega) (fun _ => by omega)

/-! ### Input-tape operation stream and linear 1-work-tape replay checker -/

/-- One step's action on the read-only input tape. -/
structure InOp where
  /-- Expected symbol under the input-tape head. -/
  exp : Option Bool
  /-- Head movement direction (`-1`, `0`, or `+1`). -/
  mov : SignType
  deriving DecidableEq

/-- Fixed 4-bit serialization of an `InOp`. -/
@[expose] def encInOpFun (op : InOp) : List Bool :=
  encOptBool op.exp ++ encSign2 op.mov

private lemma encInOpFun_len (op : InOp) : (encInOpFun op).length = 4 := by
  rcases op with ⟨e, m⟩
  rcases e with _ | (_ | _) <;> cases m <;> rfl

/-- Injectivity of `encInOpFun`. -/
lemma encInOpFun_inj : Function.Injective encInOpFun := by
  rintro ⟨e1, m1⟩ ⟨e2, m2⟩ h
  simp only [encInOpFun] at h
  obtain ⟨h1, h2⟩ := List.append_inj h (by cases e1 <;> cases e2 <;> rfl)
  rw [encOptBool_inj h1, encSign2_inj h2]

/-- Fixed 4-bit embedding of `InOp` into `List Bool`. -/
@[expose] def encInOp : InOp ↪ List Bool := ⟨encInOpFun, encInOpFun_inj⟩

/-- One-step update of the 1-based input-head position on input `raw`. -/
@[expose] def nextInPos (raw : List Bool) (p : ℕ) : SignType → ℕ
  | .zero => p
  | .neg => p - 1
  | .pos => if p = 0 ∨ (if p = 0 then none else raw[p - 1]?).isSome then p + 1 else p

/-- Pure reference semantics for checking `InOp`s on binary input `raw`. -/
@[expose] def simInTape (raw : List Bool) : List InOp → ℕ → Bool
  | [], _ => true
  | op :: rest, p =>
    let sym : Option Bool := if p = 0 then none else raw[p - 1]?
    if sym = op.exp then
      simInTape raw rest (nextInPos raw p op.mov)
    else false

/-- Work-tape cell window `[0, |raw| + 1]` used while copying and replaying `raw`. -/
private abbrev inTapeCells (raw : List Bool) : Finset ℤ :=
  Finset.Icc 0 (raw.length + 1 : ℕ)

private inductive InState
  | init
  | copyTag (nonEmpty : Bool)
  | copyBit
  | rewind
  | readExp0 (atLeft : Bool)
  | readExp1 (atLeft isSome : Bool)
  | readMov0 (atLeft : Bool)
  | readMov1 (atLeft b0 : Bool)
  | checkLeft
  deriving DecidableEq

private instance : Finite InState := by
  let g : InState → Unit ⊕ Bool ⊕ Unit ⊕ Unit ⊕ Bool ⊕ (Bool × Bool) ⊕ Bool ⊕
      (Bool × Bool) ⊕ Unit := fun
    | .init => .inl ()
    | .copyTag b => .inr (.inl b)
    | .copyBit => .inr (.inr (.inl ()))
    | .rewind => .inr (.inr (.inr (.inl ())))
    | .readExp0 a => .inr (.inr (.inr (.inr (.inl a))))
    | .readExp1 a s => .inr (.inr (.inr (.inr (.inr (.inl (a, s))))))
    | .readMov0 a => .inr (.inr (.inr (.inr (.inr (.inr (.inl a))))))
    | .readMov1 a b => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (a, b))))))))
    | .checkLeft => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ())))))))
  exact Finite.of_injective g fun a b h => by cases a <;> cases b <;> simp_all [g]

private def inAct (st : InState) (inp work : Option Bool) : Action 1 Bool InState :=
  match st, inp with
  | .init, _ => ⟨0, fun _ => (none, 1), none, some (.copyTag false)⟩
  | .copyTag _, some true => ⟨1, fun _ => (none, 0), none, some .copyBit⟩
  | .copyTag false, some false => ⟨1, fun _ => (none, 0), none, some (.readExp0 false)⟩
  | .copyTag true, some false => ⟨1, fun _ => (none, -1), none, some .rewind⟩
  | .copyBit, some b => ⟨1, fun _ => (some (some b), 1), none, some (.copyTag true)⟩
  | .rewind, _ =>
    if work.isSome then ⟨0, fun _ => (none, -1), none, some .rewind⟩
    else ⟨0, fun _ => (none, 1), none, some (.readExp0 false)⟩
  | .readExp0 _, none => ⟨0, fun _ => (none, 0), some true, none⟩
  | .readExp0 a, some false =>
    if work = none then ⟨1, fun _ => (none, 0), none, some (.readExp1 a false)⟩
    else ⟨0, fun _ => (none, 0), some false, none⟩
  | .readExp0 a, some true => ⟨1, fun _ => (none, 0), none, some (.readExp1 a true)⟩
  | .readExp1 a false, some _ => ⟨1, fun _ => (none, 0), none, some (.readMov0 a)⟩
  | .readExp1 a true, some e1 =>
    if work = some e1 then ⟨1, fun _ => (none, 0), none, some (.readMov0 a)⟩
    else ⟨0, fun _ => (none, 0), some false, none⟩
  | .readMov0 a, some m0 => ⟨1, fun _ => (none, 0), none, some (.readMov1 a m0)⟩
  | .readMov1 a m0, some m1 =>
    match decodeMov2 m0 m1 with
    | .zero => ⟨1, fun _ => (none, 0), none, some (.readExp0 a)⟩
    | .pos =>
      if a || work.isSome then ⟨1, fun _ => (none, 1), none, some (.readExp0 false)⟩
      else ⟨1, fun _ => (none, 0), none, some (.readExp0 false)⟩
    | .neg =>
      if a then ⟨1, fun _ => (none, 0), none, some (.readExp0 true)⟩
      else ⟨1, fun _ => (none, -1), none, some .checkLeft⟩
  | .checkLeft, _ => ⟨0, fun _ => (none, 0), none, some (.readExp0 work.isNone)⟩
  | _, none => ⟨0, fun _ => (none, 0), some false, none⟩

private def inTapeCheckTM : MultiTapeTM 1 Bool InState :=
  MultiTapeTM.ofTr .init fun st inp w => inAct st inp (w 0)

private lemma inTapeCheckTM_tr (st : InState) (inp work : Option Bool) :
    inTapeCheckTM.tr st inp (fun _ => work) = inAct st inp work :=
  tr_ofTr ..

private lemma mem_inTapeCells_nat (raw : List Bool) {p : ℕ} (hp : p ≤ raw.length + 1) :
    (p : ℤ) ∈ inTapeCells raw := by
  simp only [inTapeCells, Finset.mem_Icc]
  omega

private lemma seg_inCopy_rewind (pre tail : List Bool) :
    ∀ m ≤ pre.length,
      Seg inTapeCheckTM (inTapeCells pre)
        (cfgAt (delimit pre ++ tail) (some .rewind) (2 * pre.length + 2) (wordTape pre) (m : ℕ) [])
        (cfgAt (delimit pre ++ tail) (some (.readExp0 false)) (2 * pre.length + 2) (wordTape pre) 1
          [])
        (m + 1) := by
  intro m
  induction m with
  | zero =>
    intro _
    exact seg_step_stay inTapeCheckTM_tr .rewind (some (.readExp0 false)) (wordTape pre) none 1 none
      (mem_inTapeCells_nat pre (p := 0) (Nat.zero_le _))
      (mem_inTapeCells_nat pre (p := 1) (Nat.le_add_left 1 _))
      rfl (by simp [inAct, wordTape_zero]) rfl (by simp)
  | succ m' ihm =>
    intro hm'
    have hsome : (wordTape pre ((m' + 1 : ℕ) : ℤ)).isSome = true := by
      rw [wordTape_of_pos pre (by omega) hm', Option.isSome_some]
    exact ((seg_step_stay inTapeCheckTM_tr .rewind (some .rewind) (wordTape pre) none (-1) none
      (mem_inTapeCells_nat pre (p := m' + 1) (by omega))
      (mem_inTapeCells_nat pre (p := m') (by omega))
      rfl (by simp only [inAct, hsome, ↓reduceIte]) rfl (by simp)).trans
      (ihm (by omega))).mono (by omega)

private lemma delimit_append_drop_eq (pre suf tail : List Bool) :
    (delimit (pre ++ suf) ++ tail).drop (2 * pre.length) = delimit suf ++ tail := by
  induction pre with
  | nil => rfl
  | cons a as ih =>
    rw [List.cons_append, delimit_cons, List.length_cons, Nat.mul_succ]
    exact ih

private lemma seg_inCopy (raw tail : List Bool) :
    ∀ (pre suf : List Bool), pre ++ suf = raw →
      Seg inTapeCheckTM (inTapeCells raw)
        (cfgAt (delimit raw ++ tail) (some (.copyTag (!pre.isEmpty)))
          (2 * pre.length + 1) (wordTape pre) (pre.length + 1 : ℕ) [])
        (cfgAt (delimit raw ++ tail) (some (.readExp0 false))
          (2 * raw.length + 2) (wordTape raw) 1 [])
        (2 * suf.length + raw.length + 2) := by
  intro pre suf
  induction suf generalizing pre with
  | nil =>
    intro hcat
    obtain rfl : pre = raw := by simpa using hcat
    have hdrop_f : (delimit pre ++ tail).drop (2 * pre.length) = false :: tail := by
      simpa only [List.append_nil, delimit_nil, List.singleton_append] using
        delimit_append_drop_eq pre [] tail
    obtain ⟨hin, _⟩ := inputAt_of_drop (pos := 2 * pre.length + 1) (by omega) hdrop_f
    cases hne : pre.isEmpty with
    | true =>
      obtain rfl : pre = [] := List.isEmpty_iff.mp hne
      simp only [List.length_nil, mul_zero, zero_add] at hin
      have hmem := mem_inTapeCells_nat [] (p := 1) le_rfl
      exact (seg_step_adv inTapeCheckTM_tr (.copyTag false) (some (.readExp0 false)) (wordTape [])
        none 0 hmem hmem hin rfl rfl rfl (by simp)).mono (by omega)
    | false =>
      have hst0 := seg_step_adv inTapeCheckTM_tr (.copyTag true) (some .rewind) (wordTape pre)
        none (-1) (mem_inTapeCells_nat pre (p := pre.length + 1) le_rfl)
        (mem_inTapeCells_nat pre (p := pre.length) (Nat.le_succ _))
        hin rfl rfl rfl (by simp)
      simp only [Bool.not_false, List.length_nil]
      exact (hst0.trans (seg_inCopy_rewind pre tail pre.length le_rfl)).mono (by omega)
  | cons b suf ih =>
    intro hcat
    have hdrop : (delimit raw ++ tail).drop (2 * pre.length) =
        true :: b :: (delimit suf ++ tail) := by
      simpa only [hcat, delimit_cons, List.cons_append] using
        delimit_append_drop_eq pre (b :: suf) tail
    obtain ⟨hin0, hd1⟩ := inputAt_of_drop (pos := 2 * pre.length + 1) (by omega) hdrop
    obtain ⟨hin1, _⟩ :=
      inputAt_of_drop (pos := 2 * pre.length + 2) (by omega) (by simpa using hd1)
    have hpre_lt : pre.length + 1 ≤ raw.length := by
      have hlen := congrArg List.length hcat
      grind
    have hmem0 := mem_inTapeCells_nat raw (p := pre.length + 1) (by omega)
    have hmem1 : (((pre ++ [b]).length + 1 : ℕ) : ℤ) ∈ inTapeCells raw :=
      mem_inTapeCells_nat raw (by grind)
    have hst0 := seg_step_adv inTapeCheckTM_tr (.copyTag (!pre.isEmpty)) (some .copyBit)
      (wordTape pre) none 0 hmem0 hmem0 hin0 rfl rfl rfl (by simp)
    have hst1 := seg_step_adv inTapeCheckTM_tr (pos' := 2 * (pre ++ [b]).length + 1)
      .copyBit (some (.copyTag true)) (wordTape pre) (some (some b)) 1 hmem0 hmem1 hin1 rfl
      (by grind) (wordTape_update_append_nat pre b) (by simp)
    have hrec := ih (pre ++ [b]) (by simpa [List.append_assoc] using hcat)
    simp only [List.isEmpty_append, List.isEmpty_cons, Bool.and_false, Bool.not_false] at hrec
    exact ((hst0.trans hst1).trans hrec).mono (by grind)

private lemma seg_inReplay_move {raw w : List Bool} {pos p : ℕ} {mov : SignType} {m0 m1 : Bool}
    (hp : p ≤ raw.length + 1) (hin3 : inputAt w (min (pos + 3) (w.length + 1)) = some m1)
    (hdm : decodeMov2 m0 m1 = mov) :
    nextInPos raw p mov ≤ raw.length + 1 ∧
    Seg inTapeCheckTM (inTapeCells raw)
      (cfgAt w (some (.readMov1 (decide (p = 0)) m0)) (pos + 3) (wordTape raw) (p : ℤ) [])
      (cfgAt w (some (.readExp0 (decide (nextInPos raw p mov = 0))))
        (pos + 4) (wordTape raw) (nextInPos raw p mov : ℤ) []) 2 := by
  have hmem_p := mem_inTapeCells_nat raw hp
  cases mov with
  | zero =>
    exact ⟨hp, (seg_step_adv inTapeCheckTM_tr (.readMov1 (decide (p = 0)) m0)
      (some (.readExp0 (decide (p = 0)))) (wordTape raw) none 0 hmem_p hmem_p hin3
      (by simp [inAct, hdm]) rfl rfl (by simp)).mono (Nat.le_succ 1)⟩
  | pos =>
    set c := p = 0 ∨ (if p = 0 then none else raw[p - 1]?).isSome
    have hcond : (decide (p = 0) || (wordTape raw (p : ℤ)).isSome) = decide c := by
      rw [wordTape_eq_inputAt, inputAt]
      by_cases h0 : p = 0
      · simp [c, h0]
      · simp only [c, h0, decide_false, Bool.false_or, ↓reduceIte, false_or]
        rw [Bool.eq_iff_iff, decide_eq_true_eq]
    by_cases hc : c
    · have hp1 : nextInPos raw p .pos = p + 1 := by simp [nextInPos, c, hc]
      have hp1_le : p + 1 ≤ raw.length + 1 := by grind
      refine ⟨hp1.symm ▸ hp1_le, ?_⟩
      rw [hp1, show decide (p + 1 = 0) = false by simp]
      exact (seg_step_adv inTapeCheckTM_tr (.readMov1 (decide (p = 0)) m0) (some (.readExp0 false))
        (wordTape raw) none 1 hmem_p (mem_inTapeCells_nat raw hp1_le) hin3
        (by simp [inAct, hdm, hcond, hc]) rfl rfl (by simp)).mono (Nat.le_succ 1)
    · have hp1 : nextInPos raw p .pos = p := by simp [nextInPos, c, hc]
      have hp0 : decide (p = 0) = false := decide_eq_false (fun h => hc (Or.inl h))
      refine ⟨hp1.symm ▸ hp, ?_⟩
      rw [hp1]
      rw [hp0] at hcond ⊢
      exact (seg_step_adv inTapeCheckTM_tr (.readMov1 false m0) (some (.readExp0 false))
        (wordTape raw) none 0 hmem_p hmem_p hin3
        (by simp [inAct, hdm, hcond, hc]) rfl rfl (by simp)).mono (Nat.le_succ 1)
  | neg =>
    have hp1_le : p - 1 ≤ raw.length + 1 := by omega
    have hmem_p1 := mem_inTapeCells_nat raw hp1_le
    refine ⟨hp1_le, ?_⟩
    by_cases hp0 : p = 0
    · subst hp0
      exact (seg_step_adv inTapeCheckTM_tr (.readMov1 (decide (0 = 0)) m0) (some (.readExp0 true))
        (wordTape raw) none 0 hmem_p hmem_p hin3 (by simp [inAct, hdm]) rfl rfl (by simp)).mono
        (Nat.le_succ 1)
    · have hstA := seg_step_adv inTapeCheckTM_tr (.readMov1 (decide (p = 0)) m0) (some .checkLeft)
        (wordTape raw) none (-1) hmem_p hmem_p1 hin3 (by simp [inAct, hdm, hp0]) rfl rfl
        (by grind [SignType.coe_neg_one])
      have hisNone : (wordTape raw ((p - 1 : ℕ) : ℤ)).isNone = decide (p - 1 = 0) := by
        by_cases h1 : p - 1 = 0
        · simp [h1, wordTape_zero]
        · simp [wordTape_of_pos raw (p := p - 1) (by omega) (by omega), h1]
      exact hstA.trans (seg_step_stay inTapeCheckTM_tr (w := w) (pos := pos + 4) .checkLeft
        (some (.readExp0 (decide (p - 1 = 0)))) (wordTape raw) none 0 none hmem_p1 hmem_p1 rfl
        (by simp [inAct, hisNone]) rfl (by simp))

private lemma seg_inReplay (raw w : List Bool) :
    ∀ (ops : List InOp) (pos p : ℕ),
      1 ≤ pos → p ≤ raw.length + 1 →
      w.drop (pos - 1) = ops.flatMap (fun op => encInOp op) →
      ∃ (p' : ℕ) (h' : ℤ),
        Seg inTapeCheckTM (inTapeCells raw)
          (cfgAt w (some (.readExp0 (decide (p = 0)))) pos (wordTape raw) (p : ℤ) [])
          (cfgAt w none p' (wordTape raw) h' [simInTape raw ops p])
          (5 * ops.length + 1) := by
  intro ops
  induction ops with
  | nil =>
    intro pos p _ hp hdrop
    have hmem := mem_inTapeCells_nat raw hp
    exact ⟨pos, p, seg_step_stay inTapeCheckTM_tr (.readExp0 (decide (p = 0))) none (wordTape raw)
      none 0 (some true) hmem hmem (inputAt_of_drop_nil (by simpa using hdrop)) rfl rfl (by simp)⟩
  | cons op rest ih =>
    intro pos p hpos hp hdrop
    simp only [List.flatMap_cons, List.length_cons] at hdrop ⊢
    rcases op with ⟨exp, mov⟩
    obtain ⟨e0, e1, he_eq⟩ : ∃ e0 e1, encOptBool exp = [e0, e1] := by
      rcases exp with _ | _ <;> exact ⟨_, _, rfl⟩
    obtain ⟨m0, m1, hm_eq, hdm⟩ : ∃ m0 m1, encSign2 mov = [m0, m1] ∧ decodeMov2 m0 m1 = mov := by
      cases mov <;> exact ⟨_, _, rfl, rfl⟩
    rw [show encInOp ⟨exp, mov⟩ ++ rest.flatMap (fun op => encInOp op) =
        e0 :: e1 :: m0 :: m1 :: rest.flatMap (fun op => encInOp op) by
      simp [encInOp, encInOpFun, he_eq, hm_eq]] at hdrop
    obtain ⟨hin0, hd1⟩ := inputAt_of_drop (pos := pos) hpos hdrop
    obtain ⟨hin1, hd2⟩ := inputAt_of_drop (pos := pos + 1) (by omega) (by simpa using hd1)
    obtain ⟨hin2, hd3⟩ := inputAt_of_drop (pos := pos + 2) (by omega) (by simpa using hd2)
    obtain ⟨hin3, hd4⟩ := inputAt_of_drop (pos := pos + 3) (by omega) (by simpa using hd3)
    have hmem_p := mem_inTapeCells_nat raw hp
    by_cases hmatch : (if p = 0 then none else raw[p - 1]?) = exp
    · have hs01 := seg_readExp_match inTapeCheckTM_tr (s0 := .readExp0 (decide (p = 0)))
        (s1f := .readExp1 (decide (p = 0)) false) (s1t := .readExp1 (decide (p = 0)) true)
        (sNext := .readMov0 (decide (p = 0))) hmem_p he_eq hin0 hin1
        (fun h0 => by simp [inAct, h0]) (fun _ => rfl) rfl
        (fun b hb => by simp [inAct, hb]) ((wordTape_eq_inputAt raw p).trans hmatch)
      have hs2 := seg_step_adv inTapeCheckTM_tr (.readMov0 (decide (p = 0)))
        (some (.readMov1 (decide (p = 0)) m0)) (wordTape raw) none 0 hmem_p hmem_p hin2
        rfl rfl rfl (by simp)
      obtain ⟨hp1_le, hs3⟩ := seg_inReplay_move hp hin3 hdm
      obtain ⟨p', h', hrec⟩ :=
        ih (pos + 4) (nextInPos raw p mov) (by omega) hp1_le (by simpa using hd4)
      exact ⟨p', h', by
        simpa only [simInTape, hmatch, ↓reduceIte] using
          (((hs01.trans hs2).trans hs3).trans hrec).mono (by omega)⟩
    · have hmatch' : wordTape raw (p : ℤ) ≠ exp := by rwa [wordTape_eq_inputAt]
      obtain ⟨p', hseg⟩ := seg_readExp_mismatch inTapeCheckTM_tr
        (s0 := .readExp0 (decide (p = 0))) (s1 := .readExp1 (decide (p = 0)) true)
        (tape := wordTape raw) hmem_p he_eq hin0 hin1
        (fun h0 => by simp [inAct, ← h0, hmatch']) rfl
        (fun b hb => by simp [inAct, ← hb, hmatch'])
      exact ⟨p', p, by simpa only [simInTape, hmatch, ↓reduceIte] using hseg.mono (by omega)⟩

/-- Replaying an input-tape `InOp` stream against a raw input word `raw` is computable in linear
time and space `O(|raw| + |ops|)`. -/
lemma simInTape_inO :
    ComputableInOWithOutput (fun p : List Bool × List InOp => simInTape p.1 p.2 1)
      (encProd encBits (encList encInOp)) encBool
      (fun p => (encProd encBits (encList encInOp) p).length)
      (fun p => (encProd encBits (encList encInOp) p).length) := by
  let encFlatIn : List InOp ↪ List Bool := encFlatList encInOp 4 (by decide) encInOpFun_len
  have hflat_len (ops : List InOp) : (encFlatIn ops).length = 4 * ops.length :=
    length_encFlatList encInOp 4 (by decide) encInOpFun_len ops
  have hrun := computableInTimeAndSpace_of_seg inTapeCheckTM .init (fun _ => rfl)
    (encIn := encProd encBits encFlatIn) (f := fun p => simInTape p.1 p.2 1)
    (T := fun p => 3 * p.1.length + 5 * p.2.length + 5) (S := fun p => p.1.length + 2)
    fun ⟨raw, ops⟩ => by
      set w := encProd encBits encFlatIn (raw, ops)
      have hs0 := seg_step_stay inTapeCheckTM_tr (w := w) (pos := 1) .init (some (.copyTag false))
        (wordTape []) none 1 none (mem_inTapeCells_nat raw (p := 0) (Nat.zero_le _))
        (mem_inTapeCells_nat raw (p := 1) (by omega)) rfl rfl rfl (by simp)
      have hcopy := seg_inCopy raw (ops.flatMap (fun op => encInOp op)) [] raw rfl
      simp only [List.isEmpty_nil, Bool.not_true, List.length_nil, mul_zero, zero_add] at hcopy
      have hdrop_ops : w.drop (2 * raw.length + 2 - 1) = ops.flatMap (fun op => encInOp op) := by
        rw [show w = delimit raw ++ ops.flatMap (fun op => encInOp op) from rfl,
          show 2 * raw.length + 2 - 1 = (delimit raw).length by enc_len, List.drop_left' rfl]
      obtain ⟨p', h', hrep⟩ := seg_inReplay raw w ops (2 * raw.length + 2) 1 (by omega)
        (by omega) hdrop_ops
      simp only [Nat.one_ne_zero, decide_false, Nat.cast_one] at hrep
      refine ⟨0, (raw.length + 1 : ℕ), p', wordTape raw, h', by grind [Int.card_Icc], ?_⟩
      rw [← wordTape_nil]
      exact ((hs0.trans hcopy).trans hrep).mono (by grind)
  have hflat_inO : ComputableInOWithOutput (fun p : List Bool × List InOp => simInTape p.1 p.2 1)
      (encProd encBits encFlatIn) encBool
      (fun p => (encProd encBits encFlatIn p).length)
      (fun p => (encProd encBits encFlatIn p).length) :=
    ComputableInOWithOutput.of_bounds hrun 8
      (fun _ => by enc_len [hflat_len]) (fun _ => by enc_len [hflat_len]) (fun _ => by enc_len)
  have hconv :
    ComputableInOWithOutput id (encProd encBits (encList encInOp)) (encProd encBits encFlatIn)
      (fun p => (encProd encBits (encList encInOp) p).length)
      (fun p => (encProd encBits (encList encInOp) p).length) :=
    (((ComputableInOWithOutput.fst encBits (encList encInOp)).prod
      (((stripFrames_inO encInOp).of_enc_eq (encC := encFlatIn) fun _ => rfl).comp_linear
        (ComputableInOWithOutput.snd encBits (encList encInOp)))).mono 4
      (fun _ => by omega) (fun _ => by omega)).of_enc_eq fun _ => rfl
  exact (hflat_inO.comp_linear hconv).mono 2 (fun _ => by omega) (fun _ => by omega)

end Cslib.Complexity.LinearNTIME
