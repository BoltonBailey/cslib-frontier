/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Hierarchy.ParityPrelude
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Machine.InputFromTape
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.MarkWork.ExtendTapes
import CslibFrontier.Computability.Machines.Turing.MultiTape.Run
import CslibFrontier.Tactic.EncLen
import Mathlib.Data.Fin.Tuple.Embedding
import Mathlib.Tactic.FinCases

/-!
# Generating a certificate on the parity diagonal's work tapes

Place the unary scanner's left marker, run the shared counted bit scanner and rewind
the three heads. Its native run list has one occurrence per certificate of the
requested length. Append the guessed certificate to the framed input and mark both virtual
scanners. The original input cursor and unselected work tapes are preserved.
-/

namespace Cslib.Complexity.Diagonal

open Turing Turing.MultiTapeTM Turing.MultiTapeCTM Turing.MultiTapeMachine
open Turing.MultiTapeTM.Universal Turing.MultiTapeTM.Universal.WorkTranscriptRow
open Encoding (delimit undelimit)

variable {input : List Bool}

private noncomputable abbrev markAt {K : ℕ} (i : Fin K) :=
  (MultiTapeTM.markWork Bool (some true)).extendTapes (tapeEmb i)

/-- The state of the certificate scanner, including its initial left marker write. -/
private abbrev ParityCertificateState := MarkWorkState ⊕ (Unit ⊕ Bool)

private noncomputable def certificateScanner : MultiTapeCTM 3 Bool ParityCertificateState :=
  (ofDeterministic (markAt 1)).seq guessReadWords

private theorem certificateScanner_nonblocking : certificateScanner.Nonblocking :=
  (nonblocking_ofDeterministic _).seq guessReadWords_nonblocking

private theorem runFrom_markAt {K : ℕ} (i : Fin K) (c : Cfg K Bool Unit input) :
    RunsBetween (markAt i) c
      { c with
        workTapes := Function.update c.workTapes i
          (Function.update (c.workTapes i) (c.workTapePos i - 1) (some true)) }
      2 (K * (2 + 1)) :=
  RunsBetween.of_runFrom (runFrom_markWork_tapeEmb (some true) i (c.withState _) rfl)

private theorem certificateScanner_runs (p : Fin (input.length + 2)) (n : ℕ) :
    let c := wordsCfgAt input p (some certificateScanner.initial) ![encUnary n, [], []] []
    certificateScanner.HaltsWithin (2 * n + 5) c ∧
      (certificateScanner.runList (2 * n + 5) c).Perm
        ((BitString.enumList n).map fun bits => (guessReadReady p n bits).withState none) := by
  intro c
  let cfg := wordsCfgAt input p (some (markAt (1 : Fin 3)).q₀) ![encUnary n, [], []] []
  have hfirst : (markAt (1 : Fin 3)).runFrom cfg 2 =
      (guessReadCfg p n none 0 []).withState (none : Option MarkWorkState) := by
    rw [runFrom_markWork_tapeEmb _ _ _ rfl]
    refine Cfg.ext rfl rfl (funext fun j => by
      fin_cases j <;> simp [cfg, wordsCfgAt, guessReadCfg, Cfg.withState])
      (funext fun j => by fin_cases j <;> rfl) rfl
  have hm := haltsWithin_runList_guessReadWords p n
  have h := haltsWithin_runList_ofDeterministic_seq (markAt (1 : Fin 3)) guessReadWords
    (Config.emptyOracleEquiv.symm cfg) guessReadWords_nonblocking hfirst rfl hm.1
  rw [show 2 * n + 5 = 2 + (2 * n + 3) by omega]
  exact ⟨h.1, h.2 ▸ (hm.2.map _).trans (List.Perm.of_eq (List.map_map ..))⟩

/-- Place the left marker and generate one occurrence of every word of the unary length on
three selected work tapes. The selected words are length, initially blank marker, and guess. -/
private noncomputable def parityCertificateScanner {K : ℕ} (e : Fin 3 ↪ Fin K) :
    MultiTapeCTM K Bool ParityCertificateState := certificateScanner.extendTapes e

/-- The buffered certificate scanner has a transition at every live configuration. -/
private theorem parityCertificateScanner_nonblocking {K : ℕ} (e : Fin 3 ↪ Fin K) :
    (parityCertificateScanner e).Nonblocking := certificateScanner_nonblocking.extendTapes e

/-- Reindexing the scanner onto the diagonal's work tapes preserves its all-branches clock
and the exact certificate multiplicities. -/
private theorem parityCertificateScanner_runs {K : ℕ} (e : Fin 3 ↪ Fin K)
    (c : Cfg K Bool Unit input) (n : ℕ)
    (hword : ∀ j : Fin 3, c.workTapes (e j) = tapeOfList (![encUnary n, [], []] j))
    (hhead : ∀ j, c.workTapePos (e j) = 0) (hout : c.output = []) :
    let tm := parityCertificateScanner e
    let init := c.withState (some tm.initial)
    tm.HaltsWithin (2 * n + 5) init ∧
      (tm.runList (2 * n + 5) init).Perm ((BitString.enumList n).map fun bits =>
        embed e ((guessReadReady c.inputPos n bits).withState none) c.workTapes c.workTapePos) := by
  intro tm init
  let cfg := Config.emptyOracleEquiv.symm
    (wordsCfgAt input c.inputPos (some certificateScanner.initial) ![encUnary n, [], []] [])
  have hi : (cfg.embed e c.workTapes c.workTapePos).tapes = init := by
    change embed e cfg.tapes c.workTapes c.workTapePos = init
    exact (Cfg.ext rfl rfl (funext hword) (funext hhead) hout : viewCfg e init = cfg.tapes) ▸
      embed_viewCfg e init
  have hs := certificateScanner_runs c.inputPos n
  rw [← hi]
  refine ⟨hs.1.embed certificateScanner_nonblocking e cfg _ _ _, ?_⟩
  rw [show tm = certificateScanner.extendTapes e from rfl, runList_embed]
  exact (hs.2.map _).trans (List.Perm.of_eq (List.map_map ..))

/-- The configuration after appending the certificate and placing the virtual input
and controller markers to the left of their parked heads. -/
private def parityAttachedCfg {K : ℕ} (ports : Fin 3 ↪ Fin K) (readMarker : Fin K)
    (c : Cfg K Bool Unit input) (v : List Bool) : Cfg K Bool Unit input :=
  let packed := Function.update c.workTapes (ports 2) (tapeOfList (delimit input ++ v))
  let virtualMarked := Function.update packed (ports 1)
    (Function.update (packed (ports 1)) (c.workTapePos (ports 1) - 1) (some true))
  { c with
    workTapes := Function.update virtualMarked readMarker
      (Function.update (virtualMarked readMarker) (c.workTapePos readMarker - 1) (some true)) }

/-- Append the guessed certificate to the framed input. The embedding selects the guess,
marker scratch and framed input in that order. After the append, the scratch tape becomes
the virtual input marker, and the controller's read scanner receives its own marker. -/
private noncomputable def parityAttachCertificate {K : ℕ} (ports : Fin 3 ↪ Fin K)
    (readMarker : Fin K) :=
  (((appendWorkField false (Function.Embedding.refl (Fin 3))).extendTapes ports).seq
    (markAt (ports 1))).seq (markAt readMarker)

/-- Attaching a certificate keeps all other cells and heads. Its native clock is linear in
the lengths of the original input and the certificate. -/
private theorem parityAttachCertificate_run {K : ℕ} (ports : Fin 3 ↪ Fin K)
    (readMarker : Fin K) (c : Cfg K Bool Unit input) (v : List Bool)
    (hword : ∀ j : Fin 3, c.workTapes (ports j) = tapeOfList (![v, [], delimit input] j))
    (hhead : ∀ j, c.workTapePos (ports j) = 0) :
    let tm := parityAttachCertificate ports readMarker
    tm.runFrom (c.withState (some tm.q₀)) (5 * v.length + 2 * (delimit input).length + 19) =
      (parityAttachedCfg ports readMarker c v).withState none := by
  intro tm
  have ha := appendWorkField_run false (Function.Embedding.refl (Fin 3))
    input c.inputPos.val ![v, [], delimit input] rfl
  dsimp only [Function.Embedding.refl_apply, Bool.false_eq_true, ite_false] at ha
  rw [show 5 * v.length + 2 * (delimit input).length + 19 =
    4 * v.length + 2 * (delimit input).length + v.length + 15 + 2 + 2 by omega]
  exact (((ha.runsBetween_update ports c hword hhead).seq
    (runFrom_markAt (ports 1) _)).seq (runFrom_markAt readMarker _)).1

variable {K g s f r a m o : ℕ} {layout : TranscriptRoundTapes K g s f r a m o}

private def auxTapes (K scratch : ℕ) : Fin 5 ↪ Fin ((K + 5) + scratch) :=
  (Fin.natAddEmb K).trans (Fin.castAddEmb scratch)

private def certificateTapes (K scratch : ℕ) : Fin 3 ↪ Fin ((K + 5) + scratch) :=
  (Fin.castAddEmb 2).trans (auxTapes K scratch)

private def attachmentTapes (K scratch : ℕ) : Fin 3 ↪ Fin ((K + 5) + scratch) :=
  (⟨![2, 4, 3], by decide⟩ : Fin 3 ↪ Fin 5).trans (auxTapes K scratch)

private def controllerTape (scratch : ℕ) (i : Fin K) : Fin ((K + 5) + scratch) :=
  (i.castAdd 5).castAdd scratch

private theorem controller_ne_aux (scratch : ℕ) (j : Fin K) (i : Fin 5) :
    controllerTape scratch j ≠ auxTapes K scratch i := fun h =>
  Fin.castAdd_ne_natAdd j i ((Fin.castAddEmb scratch).injective h)

private noncomputable def loadedCfg (scratch : ℕ) (timed : TimedRoundTapes layout)
    (reserve : Fin 10 ↪ Fin K) (bound overhead : ℕ → ℕ) (x : List Bool) :
    Cfg ((K + 5) + scratch) Bool Unit x :=
  wordsCfg x none (Fin.append (parityWorkWords timed reserve bound overhead x) (fun _ => [])) []

private noncomputable def scannedCfg (scratch : ℕ) (timed : TimedRoundTapes layout)
    (reserve : Fin 10 ↪ Fin K) (bound overhead : ℕ → ℕ) (x : List Bool)
    (n : ℕ) (v : List Bool) : Cfg ((K + 5) + scratch) Bool Unit x :=
  let c := loadedCfg scratch timed reserve bound overhead x
  embed (certificateTapes K scratch) (guessReadReady c.inputPos n v) c.workTapes c.workTapePos

private theorem scannedCfg_workTape (scratch : ℕ) (timed : TimedRoundTapes layout)
    (reserve : Fin 10 ↪ Fin K) (bound overhead : ℕ → ℕ) (x : List Bool) (n : ℕ) (v : List Bool)
    (i : Fin (K + 5)) (hi : i.castAdd scratch ∉ Set.range (certificateTapes K scratch)) :
    (scannedCfg scratch timed reserve bound overhead x n v).workTapes (i.castAdd scratch) =
      tapeOfList (parityWorkWords timed reserve bound overhead x i) := by
  simp only [scannedCfg, embed, partialInv_eq_none _ hi]
  change tapeOfList (Fin.append (parityWorkWords timed reserve bound overhead x)
    (fun _ => []) (i.castAdd scratch)) = _
  rw [Fin.append_left]

private theorem scannedCfg_aux (scratch : ℕ) (timed : TimedRoundTapes layout)
    (reserve : Fin 10 ↪ Fin K) (bound overhead : ℕ → ℕ) (x : List Bool) (n : ℕ) (v : List Bool)
    (i : Fin 5) (hi : 3 ≤ i.val) :
    (scannedCfg scratch timed reserve bound overhead x n v).workTapes (auxTapes K scratch i) =
      tapeOfList ((![encUnary (bound x.length / (overhead (undelimit x).length + 1) /
        ((undelimit x).length + 1)), [], [], delimit x, []] : Fin 5 → List Bool) i) :=
  (scannedCfg_workTape scratch timed reserve bound overhead x n v (Fin.natAdd K i) fun ⟨j, hj⟩ =>
    (not_lt_of_ge hi) (congrArg Fin.val ((auxTapes K scratch).injective hj) ▸ j.isLt)).trans
    (congrArg tapeOfList (parityWorkWords_aux timed reserve bound overhead x i))

private theorem scannedCfg_workTapePos (scratch : ℕ) (timed : TimedRoundTapes layout)
    (reserve : Fin 10 ↪ Fin K) (bound overhead : ℕ → ℕ) (x : List Bool) (n : ℕ) (v : List Bool)
    (i : Fin ((K + 5) + scratch)) :
    (scannedCfg scratch timed reserve bound overhead x n v).workTapePos i = 0 := by
  simp only [scannedCfg, embed]
  split <;> rfl

/-- The diagonal input and one generated certificate on the verifier's work tapes.
Both virtual input cursors start at the origin of their corresponding data words. -/
public noncomputable def parityPreparedCfg (scratch : ℕ) (timed : TimedRoundTapes layout)
    (reserve : Fin 10 ↪ Fin K) (bound overhead : ℕ → ℕ) (x v : List Bool) :
    Cfg ((K + 5) + scratch) Bool Unit x :=
  let e := (undelimit x).length
  let n := bound x.length / (overhead e + 1) / (e + 1)
  parityAttachedCfg (attachmentTapes K scratch) (controllerTape scratch (layout.read.guess 1))
    (scannedCfg scratch timed reserve bound overhead x n v) v

/-- The entire prelude halts in linear time in input length plus the upper clock.
Its run list has one prepared configuration per certificate. -/
public theorem exists_parityPrepared (timed : TimedRoundTapes layout)
    (reserve : Fin 10 ↪ Fin K) {bound overhead : ℕ → ℕ}
    (hbound : TimeConstructible bound) (hover : ComputableInPolyTime overhead encNat encNat) :
    ∃ (scratch C : ℕ) (time : List Bool → ℕ) (Q : Type) (_ : Finite Q)
      (tm : MultiTapeCTM ((K + 5) + scratch) Bool Q), tm.Nonblocking ∧
      ∀ x : List Bool,
        let n := bound x.length / (overhead (undelimit x).length + 1) /
          ((undelimit x).length + 1)
        time x ≤ C * (x.length + bound x.length + 1) ∧
          tm.HaltsWithin (time x) (tm.initialConfig x).tapes ∧
          (tm.runList (time x) (tm.initialConfig x).tapes).Perm
            ((BitString.enumList n).map fun v =>
              (parityPreparedCfg scratch timed reserve bound overhead x v).withState none) := by
  classical
  obtain ⟨scratch, C, Q, _, loader, hload⟩ := exists_loadParityWorkWords timed reserve hbound hover
  let guess := parityCertificateScanner (certificateTapes K scratch)
  let attach := parityAttachCertificate (attachmentTapes K scratch)
    (controllerTape scratch (layout.read.guess 1))
  let phase := (ofDeterministic loader).seq guess
  have hphase_nb := (nonblocking_ofDeterministic loader).seq
    (parityCertificateScanner_nonblocking (certificateTapes K scratch))
  let n (x : List Bool) :=
    bound x.length / (overhead (undelimit x).length + 1) / ((undelimit x).length + 1)
  refine ⟨scratch, C + 34, fun x =>
      C * (x.length + bound x.length + 1) + (2 * n x + 5) + (5 * n x + 2 * (delimit x).length + 19),
    _, inferInstance, phase.seq (ofDeterministic attach),
    hphase_nb.seq (nonblocking_ofDeterministic _), fun x => ⟨?_, ?_⟩⟩
  · have hn : n x ≤ bound x.length := (Nat.div_le_self _ _).trans (Nat.div_le_self _ _)
    enc_len [Nat.add_mul]
  · let c := loadedCfg scratch timed reserve bound overhead x
    have hfirst : loader.runFrom (loader.initCfg x) (C * (x.length + bound x.length + 1)) =
        c.withState none :=
      let ⟨_, _, hrun, ⟨rfl, rfl⟩, _⟩ :=
        transformsTapes_iff_runFrom.mp (hload x) x (fun _ => []) [] ⟨rfl, rfl⟩
      initCfg_eq_wordsCfg x ▸ hrun
    have hgword (j : Fin 3) : c.workTapes (certificateTapes K scratch j) =
        tapeOfList (![encUnary (n x), [], []] j) := by
      change tapeOfList (Fin.append _ _ ((Fin.natAdd K (j.castAdd 2)).castAdd scratch)) = _
      rw [Fin.append_left, parityWorkWords_aux]
      fin_cases j <;> rfl
    have hguess := parityCertificateScanner_runs (certificateTapes K scratch) c (n x)
      hgword (fun _ => rfl) rfl
    have hprefix := haltsWithin_runList_ofDeterministic_seq loader guess
      ((ofDeterministic loader).initialConfig x) (parityCertificateScanner_nonblocking _)
      hfirst rfl hguess.1
    refine haltsWithin_runList_perm_seq_ofDeterministic attach (phase.initialConfig x)
      hphase_nb hprefix.1
      (entry := fun v => (scannedCfg scratch timed reserve bound overhead x (n x) v).withState none)
      (hprefix.2 ▸ (hguess.2.map _).trans (List.Perm.of_eq (List.map_map ..)))
      (parityPreparedCfg scratch timed reserve bound overhead x) fun v hv => ?_
    let b := scannedCfg scratch timed reserve bound overhead x (n x) v
    have hw (j : Fin 3) : b.workTapes (attachmentTapes K scratch j) =
        tapeOfList (![v, [], delimit x] j) := match j with
      | 0 => embed_workTapes_embed (e := certificateTapes K scratch) (j := 2) ..
      | 1 => scannedCfg_aux _ _ _ _ _ _ _ _ 4 (by decide)
      | 2 => scannedCfg_aux _ _ _ _ _ _ _ _ 3 (by decide)
    change attach.runFrom (b.withState (some attach.q₀))
      (5 * n x + 2 * (delimit x).length + 19) = _
    rw [← (BitString.length_of_mem_enumList hv : v.length = n x)]
    exact parityAttachCertificate_run _ _ b v hw (fun _ => scannedCfg_workTapePos ..)

/-- The buffered verifier reads its controller registers followed by the virtual word
and that word's left marker. -/
public def parityVerifierTapes (K scratch : ℕ) : Fin (K + 2) ↪ Fin ((K + 5) + scratch) :=
  let controller := (Fin.castAddEmb (n := K) 5).trans (Fin.castAddEmb scratch)
  let virtual := (⟨![3, 4], by decide⟩ : Fin 2 ↪ Fin 5).trans (auxTapes K scratch)
  Fin.Embedding.append (x := controller) (y := virtual) (by
    rw [Set.disjoint_left]
    rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
    exact controller_ne_aux scratch i _ hj.symm)

/-- The prepared configuration is exactly the existing virtual-input adapter's embedding of
an initialized transcript verifier on the framed diagonal input and the selected certificate. -/
public theorem parityPreparedCfg_view (scratch : ℕ) (timed : TimedRoundTapes layout)
    (reserve : Fin 10 ↪ Fin K) (hreserve : ∀ i, layout.FreshTape (reserve i))
    (bound overhead : ℕ → ℕ) (x v : List Bool) :
    let small := parityVerifierCfg (input := delimit x ++ v) 1 timed reserve bound overhead x
    let large := parityPreparedCfg scratch timed reserve bound overhead x v
    viewCfg (parityVerifierTapes K scratch) large =
      (InputFromTape.config true (Config.emptyOracleEquiv.symm small) x large.inputPos).tapes := by
  intro small large
  let n := bound x.length / (overhead (undelimit x).length + 1) / ((undelimit x).length + 1)
  let c := scannedCfg scratch timed reserve bound overhead x n v
  let gd := layout.read.guess 1
  let ports := attachmentTapes K scratch
  have hspos (i : Fin ((K + 5) + scratch)) : c.workTapePos i = 0 := scannedCfg_workTapePos ..
  have hbase (j : Fin K) : c.workTapes (controllerTape scratch j) =
      tapeOfList (parityWorkWords timed reserve bound overhead x (j.castAdd 5)) :=
    scannedCfg_workTape _ _ _ _ _ _ _ _ _ fun ⟨i, hi⟩ =>
      controller_ne_aux scratch j (i.castAdd 2) hi.symm
  refine Cfg.ext rfl rfl (funext fun i => ?_) (funext fun i => ?_) rfl
  · change (parityAttachedCfg ports (controllerTape scratch gd) c v).workTapes
        (parityVerifierTapes K scratch i) = (inCfg true small x).workTapes i
    induction i using Fin.addCases with
    | left j =>
      rw [show parityVerifierTapes K scratch (j.castAdd 2) = controllerTape scratch j by
        simp [parityVerifierTapes, controllerTape], inCfg_workTapes_castAdd]
      have h1 : controllerTape scratch j ≠ ports 1 := controller_ne_aux scratch j 4
      have h2 : controllerTape scratch j ≠ ports 2 := controller_ne_aux scratch j 3
      by_cases hj : j = gd
      · subst hj
        simp [parityAttachedCfg, Function.update_of_ne h1, Function.update_of_ne h2, hspos,
          hbase gd, gd, parityWorkWords_scanMarker timed reserve hreserve bound overhead x,
          small, parityVerifierCfg]
      · simp [parityAttachedCfg, Function.update_of_ne h1, Function.update_of_ne h2,
          Function.update_of_ne (show controllerTape scratch j ≠ controllerTape scratch gd from
            fun h => hj ((Fin.castAddEmb 5).injective ((Fin.castAddEmb scratch).injective h))),
          hbase j, small, parityVerifierCfg, gd, Function.update_of_ne hj]
    | right j =>
      match j with
      | 0 =>
        rw [show parityVerifierTapes K scratch (Fin.natAdd K 0) = ports 2 by
          simp [parityVerifierTapes, ports, attachmentTapes], inCfg_workTapes_vip]
        simp [parityAttachedCfg,
          Function.update_of_ne (show ports 2 ≠ controllerTape scratch gd from
            (controller_ne_aux scratch gd 3).symm)]
      | 1 =>
        rw [show parityVerifierTapes K scratch (Fin.natAdd K 1) = ports 1 by
          simp [parityVerifierTapes, ports, attachmentTapes], inCfg_workTapes_flag]
        simp [parityAttachedCfg,
          Function.update_of_ne (show ports 1 ≠ controllerTape scratch gd from
            (controller_ne_aux scratch gd 4).symm), hspos,
          show c.workTapes (ports 1) = tapeOfList [] from
            scannedCfg_aux scratch timed reserve bound overhead x n v 4 (by decide)]
  · change c.workTapePos (parityVerifierTapes K scratch i) = (inCfg true small x).workTapePos i
    rw [hspos]
    induction i using Fin.addCases <;> simp [inCfg, small, parityVerifierCfg]

end Cslib.Complexity.Diagonal
