/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.WordRAMTISP.FlatSnap
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.StreamFoldFinal
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Verified Decoder for Flat Sparse Word-RAM Snapshots

Defines the total verified decoder `decodeFlatSparseSnap` from raw bitstrings to
`Option FlatSparseSnap`, proves its soundness (`decodeFlatSparseSnap_sound`) and completeness on
valid encodings (`decodeFlatSparseSnap_enc`), and establishes its multi-tape Turing-machine time
and space bound `O(|encDecSnapIn q| + (|raw| + 1) * (decSnapW q) ^ D)` (`2 ≤ D`,
`computableInO_decodeFlatSparseSnap`). Because `encDecSnapIn` encodes `q.regs` and `q.w` in
binary via `encNat` while `decSnapW q` depends linearly on their numeric values, `decSnapT D q`
is pseudo-polynomial in `q.regs` and `q.w` (exponential in `|encDecSnapIn q|` when `regs` or `w`
grows independently of `|raw|`) and polynomial of degree `D ≥ 2` in `q.maxPC.size`. It is
quasilinear in `|raw|` in the regime `q.maxPC.size, q.regs, q.w = polylog(|raw|)` (for example,
a fixed-program Word RAM at logarithmic word width).

## Main definitions

* `Cslib.WordRAM.decodeFlatSparseSnap`: total verified decoder checking header length bounds,
  register bounds, frame prefiltering, and strictly sorted well-formed write entries.
* `Cslib.WordRAM.DecSnapBounds`, `Cslib.WordRAM.DecSnapInput`, `Cslib.WordRAM.encDecSnapIn`:
  named input record for `decodeFlatSparseSnap` preserving the exact bit-level layout of
  `((maxPC, r), (w, raw))`.
* `Cslib.WordRAM.decSnapW`, `Cslib.WordRAM.decSnapT`, `Cslib.WordRAM.DecComp`: width parameter
  and parameterized time/space budget family `|encDecSnapIn q| + (|raw| + 1) * (decSnapW q) ^ D`
  for snapshot decoding (quasilinear in `|raw|` when `maxPC.size, regs, w = polylog(|raw|)`).

## Main results

* `Cslib.WordRAM.decodeFlatSparseSnap_sound`: every decoded snapshot obeys the PC, register-count,
  `RAMSparseSnapshot.WellFormed`, write-length, and `FlatSnap` encoding bounds.
* `Cslib.WordRAM.decodeFlatSparseSnap_enc`: `decodeFlatSparseSnap` inverts `encFlatSparseSnap` on
  every well-formed snapshot within bounds.
* `Cslib.WordRAM.computableInO_decodeFlatSparseSnap`: `decodeFlatSparseSnap` is computable in time
  and space `O(|encDecSnapIn q| + (|raw| + 1) * (decSnapW q) ^ D)` for some `D ≥ 2`
  (pseudo-polynomial in the binary-encoded numeric parameters `regs` and `w`, polynomial of degree
  `D ≥ 2` in `maxPC.size`, and quasilinear in `|raw|` when `maxPC.size, regs, w = polylog(|raw|)`).

## Implementation notes

* `DecSnapInput` pairs `bounds : DecSnapBounds` with `w` and `raw` so `enc_structure encDecSnapIn`
  produces the exact bit layout `encProd (encProd encNat encNat) (encProd encNat encBits)` while
  exposing named field projections (`q.maxPC`, `q.regs`, `q.w`, `q.raw`) everywhere.
* Internal header parsing uses dedicated `DecHdrInput` / `DecHdrOutput` / `DecHdrLenInput`
  structures with `enc_structure`, avoiding nested product projection chains.
-/

public section

namespace Cslib.WordRAM

open _root_.Turing _root_.Turing.MultiTapeTM
open _root_.Turing.MultiTapeTM.ComputableInOWithOutput (weaken_same)

private abbrev TMCompO {γ β : Type*} (f : γ → β) (encA : γ ↪ List Bool) (encB : β ↪ List Bool)
    (T S : γ → ℕ) : Prop := MultiTapeTM.ComputableInOWithOutput f encA encB T S

private abbrev TMPoly {γ β : Type*} (f : γ → β) (encA : γ ↪ List Bool) (encB : β ↪ List Bool) :
    Prop := MultiTapeTM.ComputableInPolyTime f encA encB

/-! ### 1. Write-entry decoder and total snapshot decoder -/

private def decodeRAMWriteEntry (u : List Bool) : RAMWriteEntry :=
  ⟨ofBits (undelimit u), ofBits (dropDelimited u)⟩

private theorem decodeRAMWriteEntry_enc (e : RAMWriteEntry) :
    decodeRAMWriteEntry (encRAMWriteEntry e) = e := by
  rcases e with ⟨a, v⟩
  simp [decodeRAMWriteEntry, encRAMWriteEntry_apply, encRAMWriteEntryFields, encProd_apply,
    undelimit_delimit_append, dropDelimited_delimit_append, ofBits, Nat.foldr_bit_bits]

private theorem length_encRAMWriteEntry_decode_le (u : List Bool) :
    (encRAMWriteEntry (decodeRAMWriteEntry u)).length ≤ 3 * u.length + 1 := by
  rw [encRAMWriteEntry_apply, encRAMWriteEntryFields, length_encProd]
  dsimp only [decodeRAMWriteEntry]
  have h1 : (encNat (ofBits (undelimit u))).length ≤ u.length :=
    (MultiTapeTM.length_encNat_ofBits_le _).trans (length_undelimit_le u)
  have h2 : (encNat (ofBits (dropDelimited u))).length ≤ u.length :=
    (MultiTapeTM.length_encNat_ofBits_le _).trans (length_dropDelimited_le u)
  omega

private theorem decodeRAMWriteEntry_polyTime :
    TMPoly decodeRAMWriteEntry encBits encRAMWriteEntry := by
  open MultiTapeTM.ComputableInPolyTime in
  have ha := bitsToNat.comp (ComputableInDegree.of_undelimit (encIn := encBits) (encMid := encBits)
    fun _ => rfl).computableInPolyTime
  have hv := bitsToNat.comp (ComputableInDegree.of_dropDelimited
    (encIn := encBits) (encMid := encBits)
    fun _ => rfl).computableInPolyTime
  exact encRAMWriteEntry_mk_polyTime ha hv

/-- Total verified decoder from raw bits to `Option FlatSparseSnap`. -/
def decodeFlatSparseSnap (maxPC r w : ℕ) (raw : List Bool) : Option FlatSparseSnap :=
  let pcRaw := undelimit raw
  let rest1 := dropDelimited raw
  let regsRaw := undelimit rest1
  let writesRaw := dropDelimited rest1
  if decide (pcRaw.length ≤ maxPC.size) && decide (regsRaw.length ≤ r * (2 * w + 1) + 4) then
    let pc := ofBits pcRaw
    let regs := (frames regsRaw).map ofBits
    let hdrOk := decide (pc ≤ maxPC) && decide (regs.length = r) &&
      regs.all (fun v => decide (Fits w v))
    if hdrOk && prefilterFrames (3 * w + 2) raw.length writesRaw then
      let writes := (frames writesRaw).map decodeRAMWriteEntry
      if checkWritesWF w writes then some ⟨pc, regs, writes⟩ else none
    else none
  else none

/-- Soundness of `decodeFlatSparseSnap`. -/
theorem decodeFlatSparseSnap_sound {maxPC r w : ℕ} {raw : List Bool} {s : FlatSparseSnap}
    (h : decodeFlatSparseSnap maxPC r w raw = some s) :
    s.pc ≤ maxPC ∧ s.regs.length = r ∧ (s.toRAMSparse r).WellFormed w ∧
    s.writes.length ≤ raw.length ∧
    (∀ e ∈ s.writes, (encRAMWriteEntry e).length ≤ 3 * w + 1) ∧
    (encFlatSnap ⟨s.pc, s.regs⟩).length ≤ additiveTraceSnapBound maxPC r w := by
  unfold decodeFlatSparseSnap at h
  dsimp only at h
  split_ifs at h with hlen hpre hwf
  cases h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hpre
  obtain ⟨⟨⟨hpc, hrlen⟩, hregs_fit⟩, hpf⟩ := hpre
  obtain ⟨hsort, haddr_fit, hval_fit⟩ := (checkWritesWF_iff w _).mp hwf
  refine ⟨hpc, hrlen, ⟨fun i => ?_, hsort, haddr_fit, hval_fit⟩,
    by simpa using (prefilterFrames_sound hpf).1,
    fun e he => length_encRAMWriteEntry_le w e (haddr_fit e he) (hval_fit e he),
    length_encFlatSnap_le _ hpc hrlen hregs_fit⟩
  dsimp only [FlatSparseSnap.toRAMSparse]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
  exact hregs_fit _ (List.getElem_mem _)

/-- Completeness of `decodeFlatSparseSnap` on valid encodings. -/
theorem decodeFlatSparseSnap_enc {maxPC r w : ℕ} (s : FlatSparseSnap)
    (hpc : s.pc ≤ maxPC) (hrlen : s.regs.length = r)
    (hwf : (s.toRAMSparse r).WellFormed w) :
    decodeFlatSparseSnap maxPC r w (encFlatSparseSnap s) = some s := by
  have henc : encFlatSparseSnap s =
      delimit (encNat s.pc) ++ (delimit (encList encNat s.regs) ++
        encList encRAMWriteEntry s.writes) := by
    rw [encFlatSparseSnap_apply, encFlatSparseSnapFields, encProd_apply, encProd_apply]
  have hpc_len : s.pc.bits.length ≤ maxPC.size := by
    simpa [Nat.size_eq_bits_len] using Nat.size_le_size hpc
  have hregs_fit : ∀ v ∈ s.regs, Fits w v := fun v hv => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
    simpa [FlatSparseSnap.toRAMSparse, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hj] using hwf.regs_fit ⟨j, by omega⟩
  have hregs_len : (encList encNat s.regs).length ≤ r * (2 * w + 1) + 4 := by
    have hle := length_encList_le encNat s.regs (b := w) fun v hv =>
      length_encNat_le_of_lt_two_pow (hregs_fit v hv)
    rw [hrlen] at hle
    omega
  have hregs_dec : (frames (encList encNat s.regs)).map ofBits = s.regs := by
    simp only [frames_encList, List.map_map, Function.comp_def, encNat_apply, ofBits,
      Nat.foldr_bit_bits, List.map_id']
  have hws_dec :
      (frames (encList encRAMWriteEntry s.writes)).map decodeRAMWriteEntry = s.writes := by
    simp only [frames_encList, List.map_map, Function.comp_def, decodeRAMWriteEntry_enc,
      List.map_id']
  have hws_len_le : s.writes.length ≤ (encFlatSparseSnap s).length := by
    have := length_le_length_encList encRAMWriteEntry s.writes
    rw [henc, List.length_append, List.length_append]
    omega
  have hpf : prefilterFrames (3 * w + 2) (encFlatSparseSnap s).length
      (encList encRAMWriteEntry s.writes) = true :=
    (prefilterFrames_encList_iff encRAMWriteEntry s.writes hws_len_le).mpr fun e he =>
      (length_encRAMWriteEntry_le w e (hwf.addr_fit e he) (hwf.val_fit e he)).trans (by omega)
  have hall_fit : s.regs.all (fun v => decide (Fits w v)) = true :=
    List.all_eq_true.mpr fun v hv => decide_eq_true (hregs_fit v hv)
  have hwf_b : checkWritesWF w s.writes = true :=
    (checkWritesWF_iff w s.writes).mpr ⟨hwf.writes_sorted, hwf.addr_fit, hwf.val_fit⟩
  unfold decodeFlatSparseSnap
  dsimp only
  rw [henc, undelimit_delimit_append, dropDelimited_delimit_append, undelimit_delimit_append,
    dropDelimited_delimit_append, ← henc]
  simp only [decide_eq_true hregs_len, Bool.and_self, ↓reduceIte, encNat_apply, ofBits,
    Nat.foldr_bit_bits, hregs_dec, hws_dec, decide_eq_true hpc, decide_eq_true hrlen, hall_fit, hpf,
    hwf_b]
  simp [hpc_len]

/-! ### 2. Input structure and parameterized complexity of `decodeFlatSparseSnap` -/

/-- Header dimension parameters `(maxPC, regs)` for `decodeFlatSparseSnap`. -/
structure DecSnapBounds where
  /-- Maximum allowed program counter. -/
  maxPC : ℕ
  /-- Expected register file length. -/
  regs : ℕ
  deriving DecidableEq

/-- Framed binary pair encoding of `DecSnapBounds`. -/
enc_structure encDecSnapBounds : DecSnapBounds where
  maxPC : encNat, regs : encNat

/-- Input record for `decodeFlatSparseSnap`, with the exact encoded bitstring layout of
`((maxPC, r), (w, raw))`. -/
structure DecSnapInput where
  /-- Maximum PC and register count bounds. -/
  bounds : DecSnapBounds
  /-- Word width `w`. -/
  w : ℕ
  /-- Raw encoded snapshot bitstring. -/
  raw : List Bool
  deriving DecidableEq

/-- Input encoding for `decodeFlatSparseSnap` (encoded words identical to
`encProd (encProd encNat encNat) (encProd encNat encBits)`). -/
enc_structure encDecSnapIn : DecSnapInput where
  bounds : encDecSnapBounds, w : encNat, raw : encBits

/-- Encoded words of `encDecSnapIn` match the nested tuple encoding identically. -/
private example (maxPC r w : ℕ) (raw : List Bool) :
    encDecSnapIn ⟨⟨maxPC, r⟩, w, raw⟩ =
      encProd (encProd encNat encNat) (encProd encNat encBits) ((maxPC, r), (w, raw)) :=
  rfl

/-- Maximum allowed program counter of a `DecSnapInput`. -/
abbrev DecSnapInput.maxPC (q : DecSnapInput) : ℕ := q.bounds.maxPC

/-- Expected register count of a `DecSnapInput`. -/
abbrev DecSnapInput.regs (q : DecSnapInput) : ℕ := q.bounds.regs

/-- Width parameter `q.maxPC.size + q.regs + q.w + Nat.size (q.raw.length + q.w + 1) + 1` for
`decodeFlatSparseSnap` complexity bounds. Note that `q.regs` and `q.w` are encoded in binary by
`encDecSnapIn` via `encNat`, whereas `decSnapW` is linear in their numeric values. -/
@[expose] def decSnapW (q : DecSnapInput) : ℕ :=
  q.maxPC.size + q.regs + q.w + Nat.size (q.raw.length + q.w + 1) + 1

/-- Time/space bound function `(encDecSnapIn q).length + (q.raw.length + 1) * (decSnapW q) ^ d`
for `decodeFlatSparseSnap`. Pseudo-polynomial in the binary-encoded fields `q.regs` and `q.w`
(exponential in `(encDecSnapIn q).length` in general), polynomial of degree `d` in `q.maxPC.size`,
and quasilinear in `|q.raw|` when `q.maxPC.size, q.regs, q.w = polylog(|q.raw|)`. -/
@[expose] def decSnapT (d : ℕ) (q : DecSnapInput) : ℕ :=
  (encDecSnapIn q).length + (q.raw.length + 1) * (decSnapW q) ^ d

/-- Shorthand for `MultiTapeTM.ComputableInOWithOutput` under `encDecSnapIn` and `decSnapT`. -/
abbrev DecComp {β : Type} (f : DecSnapInput → β) (encB : β ↪ List Bool) (D : ℕ) : Prop :=
  MultiTapeTM.ComputableInOWithOutput f encDecSnapIn encB (decSnapT D) (decSnapT D)

section DecoderComplexity

private theorem decSnapW_pos (q : DecSnapInput) : 1 ≤ decSnapW q := by
  unfold decSnapW
  omega

private theorem decSnapW_w_le (q : DecSnapInput) : q.w + 1 ≤ decSnapW q := by
  unfold decSnapW
  omega

private theorem decSnapT_mono {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) (q : DecSnapInput) :
    decSnapT d₁ q ≤ decSnapT d₂ q :=
  Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (decSnapW_pos q) h)) _

private theorem dec_lift {β : Type} {encB : β ↪ List Bool}
    {f : DecSnapInput → β} {d D : ℕ} (h : d ≤ D) (hf : DecComp f encB d) :
    DecComp f encB D :=
  weaken_same hf 1 fun q => by
    have := decSnapT_mono h q
    omega

private theorem dec_of_lin {β : Type} {encB : β ↪ List Bool}
    {f : DecSnapInput → β} {D : ℕ}
    (hf : TMCompO f encDecSnapIn encB (fun q => (encDecSnapIn q).length)
      (fun q => (encDecSnapIn q).length)) : DecComp f encB D :=
  weaken_same hf 1 fun _ => by
    unfold decSnapT
    omega

private theorem dec_prod {β γ : Type} {encB : β ↪ List Bool} {encC : γ ↪ List Bool}
    {f : DecSnapInput → β} {g : DecSnapInput → γ} {D : ℕ}
    (hf : DecComp f encB D) (hg : DecComp g encC D) :
    DecComp (fun q => (f q, g q)) (encProd encB encC) D :=
  weaken_same (hf.prod hg) 4 fun _ => by omega

private theorem dec_const {β : Type} {encB : β ↪ List Bool} (b : β) (D : ℕ) :
    DecComp (fun _ => b) encB D :=
  dec_of_lin (MultiTapeTM.ComputableInOWithOutput.const b)

private theorem dec_ite {β : Type} {encB : β ↪ List Bool}
    {c : DecSnapInput → Bool} {f g : DecSnapInput → β} {D : ℕ}
    (hc : DecComp c encBool D) (hf : DecComp f encB D) (hg : DecComp g encB D) :
    DecComp (fun q => if c q then f q else g q) encB D :=
  weaken_same (hc.ite hf hg) 8 fun q => by
    have : (encDecSnapIn q).length ≤ decSnapT D q := Nat.le_add_right _ _
    split_ifs <;> omega

private theorem dec_w {D : ℕ} : DecComp (fun q => q.w) encNat D :=
  dec_of_lin encDecSnapIn_w_inO

private theorem dec_raw {D : ℕ} : DecComp (fun q => q.raw) encBits D :=
  dec_of_lin encDecSnapIn_raw_inO

private theorem dec_undelimit {D : ℕ} {f : DecSnapInput → List Bool} (hf : DecComp f encBits D) :
    DecComp (fun q => undelimit (f q)) encBits D :=
  (ComputableInDegree.of_undelimit (encIn := encBits) (encMid := encBits)
    fun _ => rfl).inO_one.comp_linear hf

private theorem dec_dropDelimited {D : ℕ} {f : DecSnapInput → List Bool}
    (hf : DecComp f encBits D) :
    DecComp (fun q => dropDelimited (f q)) encBits D :=
  (ComputableInDegree.of_dropDelimited (encIn := encBits) (encMid := encBits)
    fun _ => rfl).inO_one.comp_linear hf

private theorem dec_writesRaw {D : ℕ} :
    DecComp (fun q => dropDelimited (dropDelimited q.raw)) encBits D :=
  dec_dropDelimited (dec_dropDelimited dec_raw)

private theorem encList_le_raw_mul_W {α : Type} (encA : α ↪ List Bool) {M : ℕ}
    (q : DecSnapInput) (xs : List α)
    (hlen : xs.length ≤ q.raw.length) (hel : ∀ a ∈ xs, (encA a).length ≤ M * decSnapW q) :
    (encList encA xs).length ≤ (2 * M + 1) * ((q.raw.length + 1) * decSnapW q) := by
  have hW := decSnapW_pos q
  exact (length_encList_le encA xs hel).trans
    ((Nat.mul_le_mul (hlen.trans (Nat.le_add_right _ 1))
      (by nlinarith : 2 * (M * decSnapW q) + 1 ≤ (2 * M + 1) * decSnapW q)).trans_eq (by ring))

private theorem dec_comp_pow {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f : α → β} {g : DecSnapInput → α} {T_f : α → ℕ}
    {e_f w_f : DecSnapInput → ℕ} {D d C K_l c_l : ℕ}
    (hD : 1 ≤ D) (hC : 1 ≤ C)
    (hf : TMCompO f encA encB T_f T_f) (hg : DecComp g encA D)
    (hTf : ∀ q, T_f (g q) ≤ e_f q + (q.raw.length + 1) * (w_f q) ^ d)
    (he_f : ∀ q, e_f q ≤ K_l * ((q.raw.length + 1) * decSnapW q) + c_l)
    (hw_f : ∀ q, w_f q ≤ C * decSnapW q) :
    ∃ D', D ≤ D' ∧ DecComp (fun q => f (g q)) encB D' :=
  let D' := max D d
  ⟨D', le_max_left _ _,
    comp_of_pow_budget (T := decSnapT) (len := fun q => q.raw.length) (W := decSnapW) (c_n := 1)
      hC decSnapW_pos (le_max_right D d) (decSnapT_mono (le_max_left D d))
      (fun _ => Nat.le_add_left _ _) hf hg (by simpa only [one_mul] using hTf)
      (fun q => (he_f q).trans (Nat.add_le_add_right (Nat.mul_le_mul_left K_l
        ((Nat.mul_le_mul_left _ (Nat.le_self_pow (by omega : D' ≠ 0) _)).trans
          (Nat.le_add_left _ _))) c_l))
      hw_f⟩

private theorem dec_poly_of_W {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {g : DecSnapInput → α} {h : α → β} {D K k : ℕ}
    (hg : DecComp g encA D) (hbd : ∀ q, (encA (g q)).length + 1 ≤ K * (decSnapW q) ^ k)
    (hh : TMPoly h encA encB) :
    ∃ D', D ≤ D' ∧ DecComp (fun q => h (g q)) encB D' := by
  obtain ⟨d, _, hdeg⟩ := hh.exists_degree
  refine ⟨max D (k * d), le_max_left _ _, weaken_same (hdeg.inO.comp hg) (K ^ d + 4) fun q => ?_⟩
  have h1 : ((encA (g q)).length + 1) ^ d ≤ K ^ d * (decSnapW q) ^ (k * d) :=
    (Nat.pow_le_pow_left (hbd q) d).trans_eq (by rw [mul_pow, ← pow_mul])
  have h2 : (decSnapW q) ^ (k * d) ≤ decSnapT (max D (k * d)) q :=
    ((Nat.pow_le_pow_right (decSnapW_pos q) (le_max_right D (k * d))).trans
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))).trans (Nat.le_add_left _ _)
  have := decSnapT_mono (le_max_left D (k * d)) q
  have := Nat.mul_le_mul_left (K ^ d) h2
  have hsp : (K ^ d + 4) * (decSnapT (max D (k * d)) q + 1) =
      K ^ d * decSnapT (max D (k * d)) q + 4 * decSnapT (max D (k * d)) q + K ^ d + 4 := by ring
  omega

/-- Local input record for polynomial-time snapshot header parsing. -/
private structure DecHdrInput where
  maxPC : ℕ
  regs : ℕ
  w : ℕ
  pcRaw : List Bool
  regsRaw : List Bool
  deriving DecidableEq

private enc_structure encDecHdrInput : DecHdrInput where
  maxPC : encNat, regs : encNat, w : encNat, pcRaw : encBits, regsRaw : encBits

/-- Local output record for polynomial-time snapshot header parsing. -/
private structure DecHdrOutput where
  ok : Bool
  pc : ℕ
  regs : List ℕ
  deriving DecidableEq

private enc_structure encDecHdrOutput : DecHdrOutput where
  ok : encBool, pc : encNat, regs : (encList encNat)

private def decHdrEval (p : DecHdrInput) : DecHdrOutput :=
  let pc := ofBits p.pcRaw
  let regs := (frames p.regsRaw).map ofBits
  ⟨decide (pc ≤ p.maxPC) && decide (regs.length = p.regs) &&
      regs.all (fun v => decide (Fits p.w v)),
    pc, regs⟩

private theorem dec_hdr_poly :
    TMPoly decHdrEval encDecHdrInput encDecHdrOutput := by
  open MultiTapeTM.ComputableInPolyTime in
  have hpc := bitsToNat.comp (encDecHdrInput_pcRaw_polyTime id')
  have hregs := (map bitsToNat).comp (computableInPolyTime_frames.comp
    (encDecHdrInput_regsRaw_polyTime id'))
  have hfit_all : TMPoly (fun p : DecHdrInput =>
      ((frames p.regsRaw).map ofBits).all fun v => decide (Fits p.w v))
      encDecHdrInput encBool :=
    (bool_not.comp (anyWithEncoding (encA := encNat) (encL := encList encNat)
      (htest := bool_not.comp (nat_fits_polyTime (fst encNat encNat) (snd encNat encNat)))
      (encDecHdrInput_w_polyTime id') hregs)).of_enc_eq fun p => congrArg encBool (by
        rw [Bool.eq_iff_iff]
        simp)
  have hok := bool_and' (bool_and' (binary_le' hpc (encDecHdrInput_maxPC_polyTime id'))
    (decide_eq' (unary_to_binary.comp ((length_list encNat).comp hregs))
      (encDecHdrInput_regs_polyTime id'))) hfit_all
  exact (encDecHdrOutput_mk_polyTime hok hpc hregs).of_enc_eq fun _ => rfl

private def decHdrLenOk (q : DecSnapInput) : Bool :=
  decide ((undelimit q.raw).length ≤ q.maxPC.size) &&
    decide ((undelimit (dropDelimited q.raw)).length ≤ q.regs * (2 * q.w + 1) + 4)

private def decSafeWrites (q : DecSnapInput) : List RAMWriteEntry :=
  if prefilterFrames (3 * q.w + 2) q.raw.length (dropDelimited (dropDelimited q.raw)) then
    (frames (dropDelimited (dropDelimited q.raw))).map decodeRAMWriteEntry
  else []

private def decHdrResult (q : DecSnapInput) : DecHdrOutput :=
  if decHdrLenOk q then
    decHdrEval ⟨q.maxPC, q.regs, q.w, undelimit q.raw, undelimit (dropDelimited q.raw)⟩
  else ⟨false, 0, []⟩

private theorem dec_hdr_inO :
    ∃ D : ℕ, 2 ≤ D ∧ DecComp decHdrResult encDecHdrOutput D := by
  have hmaxPC : DecComp (fun q => q.maxPC) encNat 2 :=
    dec_of_lin (encDecSnapBounds_maxPC_inO.comp_linear encDecSnapIn_bounds_inO)
  have hr : DecComp (fun q => q.regs) encNat 2 :=
    dec_of_lin (encDecSnapBounds_regs_inO.comp_linear encDecSnapIn_bounds_inO)
  have hpcRaw : DecComp (fun q => undelimit q.raw) encBits 2 := dec_undelimit dec_raw
  have hregsRaw : DecComp (fun q => undelimit (dropDelimited q.raw)) encBits 2 :=
    dec_undelimit (dec_dropDelimited dec_raw)
  have hmaxPC_sz : DecComp (fun q => q.maxPC.size) encNat 2 :=
    (MultiTapeTM.ComputableInOWithOutput.lengthNat.comp_linear
      ((MultiTapeTM.ComputableInOWithOutput.of_eq (encIn := encNat) (encMid := encBits)
        fun _ => rfl).comp_linear hmaxPC)).of_enc_eq fun q =>
      congrArg encNat (Nat.size_eq_bits_len q.maxPC).symm
  have hlenIn := dec_prod
    (dec_prod (MultiTapeTM.ComputableInOWithOutput.lengthNat.comp_linear hpcRaw) hmaxPC_sz)
    (dec_prod (MultiTapeTM.ComputableInOWithOutput.lengthNat.comp_linear hregsRaw)
      (dec_prod hr (dec_w (D := 2))))
  obtain ⟨D1, h2_D1, hhdrLenOk⟩ := dec_poly_of_W (k := 1) (K := 64) hlenIn (fun q => by
    simp only [Function.comp_apply, length_encProd, length_encNat_eq_size, pow_one]
    have := Nat.size_le_size
      ((length_undelimit_le q.raw).trans (by omega : q.raw.length ≤ q.raw.length + q.w + 1))
    have := Nat.size_le_size (((length_undelimit_le _).trans (length_dropDelimited_le q.raw)).trans
      (by omega : q.raw.length ≤ q.raw.length + q.w + 1))
    have := Nat.size_le_self q.maxPC.size
    have := Nat.size_le_self q.regs
    have := Nat.size_le_self q.w
    unfold decSnapW
    omega)
    (MultiTapeTM.ComputableInPolyTime.bool_and'
      (MultiTapeTM.ComputableInPolyTime.binary_le' (by polytime) (by polytime))
      (MultiTapeTM.ComputableInPolyTime.binary_le' (by polytime)
        (MultiTapeTM.ComputableInPolyTime.binary_add'
          (MultiTapeTM.ComputableInPolyTime.binary_mul' (by polytime) (by polytime))
          (MultiTapeTM.ComputableInPolyTime.const 4))) :
      TMPoly (fun p : (ℕ × ℕ) × (ℕ × ℕ × ℕ) =>
        decide (p.1.1 ≤ p.1.2) && decide (p.2.1 ≤ p.2.2.1 * (2 * p.2.2.2 + 1) + 4)) _ encBool)
  have hhdrLenOk1 : DecComp decHdrLenOk encBool D1 := hhdrLenOk.of_enc_eq fun _ => rfl
  have hsafeHdrIn : DecComp (fun q =>
      if decHdrLenOk q then
        (⟨q.maxPC, q.regs, q.w, undelimit q.raw, undelimit (dropDelimited q.raw)⟩ : DecHdrInput)
      else ⟨0, 0, 0, [], []⟩)
      encDecHdrInput D1 :=
    dec_ite hhdrLenOk1
      (weaken_same (T' := decSnapT D1)
        (encDecHdrInput_mk_inO (dec_lift h2_D1 hmaxPC) (dec_lift h2_D1 hr) (dec_w (D := D1))
          (dec_lift h2_D1 hpcRaw) (dec_lift h2_D1 hregsRaw))
        8 fun _ => by omega)
      (dec_const (⟨0, 0, 0, [], []⟩ : DecHdrInput) D1)
  obtain ⟨D2, hD1_D2, hhdrRes0⟩ := dec_poly_of_W (k := 2) (K := 64) hsafeHdrIn (fun q => by
    have hWsq : decSnapW q ≤ (decSnapW q) ^ 2 := Nat.le_self_pow two_ne_zero _
    simp only [encDecHdrInput_apply, encDecHdrInputFields, length_encProd, length_encNat_eq_size,
      encBits_apply]
    split_ifs with h
    · simp only [decHdrLenOk, Bool.and_eq_true, decide_eq_true_eq] at h
      have := Nat.size_le_self q.regs
      have := Nat.size_le_self q.w
      have hW_def : q.maxPC.size + q.regs + q.w + Nat.size (q.raw.length + q.w + 1) + 1 =
          decSnapW q := rfl
      nlinarith [decSnapW_pos q]
    · simp only [Nat.size_zero, List.length_nil]
      nlinarith [decSnapW_pos q]) dec_hdr_poly
  exact ⟨D2, h2_D1.trans hD1_D2,
    (dec_ite (dec_lift hD1_D2 hhdrLenOk1) hhdrRes0
      (dec_const (⟨false, 0, []⟩ : DecHdrOutput) D2)).of_enc_eq fun q =>
        congrArg encDecHdrOutput (by
          dsimp only [Function.comp_apply, decHdrResult]
          split_ifs <;> rfl)⟩

private theorem dec_prefilter_inO :
    ∃ D : ℕ, 2 ≤ D ∧
      DecComp (fun q =>
        prefilterFrames (3 * q.w + 2) q.raw.length (dropDelimited (dropDelimited q.raw)))
        encBool D := by
  have hrawLen : DecComp (fun q => q.raw.length) encNat 2 :=
    MultiTapeTM.ComputableInOWithOutput.lengthNat.comp_linear dec_raw
  obtain ⟨Dw, h2_Dw, hw3⟩ := dec_poly_of_W (k := 1) (K := 4) (dec_w (D := 2))
    (fun q => by
      rw [length_encNat_eq_size, pow_one]
      have := Nat.size_le_self q.w
      unfold decSnapW
      omega)
    (by polytime : MultiTapeTM.ComputableInPolyTime (fun x : ℕ => 3 * x + 2) encNat encNat)
  obtain ⟨_, hpf0⟩ := computableInO_prefilterFrames
  have hsz (q : DecSnapInput) :
      (3 * q.w + 2).size ≤ 4 * decSnapW q ∧ q.raw.length.size ≤ decSnapW q := by
    have := Nat.size_le_self (3 * q.w + 2)
    have := Nat.size_le_size (by omega : q.raw.length ≤ q.raw.length + q.w + 1)
    unfold decSnapW
    omega
  obtain ⟨D3, hDw_D3, hpf⟩ := dec_comp_pow (C := 8) (K_l := 32) (c_l := 16)
    (by omega) (by decide) hpf0
    (dec_prod (dec_prod hw3 (dec_lift h2_Dw hrawLen)) (dec_writesRaw (D := Dw)))
    (fun q => Nat.add_le_add_left (Nat.mul_le_mul_right _ (by
      dsimp only
      have := (length_dropDelimited_le (dropDelimited q.raw)).trans (length_dropDelimited_le q.raw)
      omega)) _)
    (fun q => by
      simp only [length_encProd, length_encNat_eq_size, encBits_apply]
      have := (length_dropDelimited_le (dropDelimited q.raw)).trans (length_dropDelimited_le q.raw)
      have := hsz q
      have := decSnapW_pos q
      nlinarith)
    (fun q => by
      dsimp only
      have := hsz q
      have := decSnapW_pos q
      omega)
  exact ⟨D3, h2_Dw.trans hDw_D3, hpf⟩

private theorem dec_safeWrites_inO :
    ∃ D : ℕ, 2 ≤ D ∧
      DecComp (fun q =>
        prefilterFrames (3 * q.w + 2) q.raw.length (dropDelimited (dropDelimited q.raw)))
        encBool D ∧
      DecComp decSafeWrites (encList encRAMWriteEntry) D := by
  obtain ⟨D3, h2_D3, hpreW⟩ := dec_prefilter_inO
  obtain ⟨_, hmapW⟩ := ComputableInOWithOutput.streamMap decodeRAMWriteEntry_polyTime
  have hsafeFrames : DecComp (fun q =>
      if prefilterFrames (3 * q.w + 2) q.raw.length (dropDelimited (dropDelimited q.raw)) then
        frames (dropDelimited (dropDelimited q.raw)) else []) (encList encBits) D3 :=
    dec_ite hpreW (computableInDegree_frames.inO_one.comp_linear (dec_writesRaw (D := D3)))
      (dec_const [] D3)
  obtain ⟨D4, hD3_D4, hsafeWsW⟩ := dec_comp_pow (C := 8) (K_l := 16) (c_l := 0)
    (by omega) (by decide) hmapW hsafeFrames
    (fun q => Nat.add_le_add_left (Nat.mul_le_mul_right _ (by
      split_ifs with h
      · have := (prefilterFrames_sound h).1
        omega
      · simp)) _)
    (fun q => by
      split_ifs with h
      · obtain ⟨hflen, hfel⟩ := prefilterFrames_sound h
        have hl := encList_le_raw_mul_W encBits (M := 6) q _ hflen fun u hu => by
          have := hfel u hu
          have := decSnapW_w_le q
          simp only [encBits_apply]
          omega
        omega
      · simp)
    (fun q => by
      have hW1 := decSnapW_pos q
      have := decSnapW_w_le q
      split_ifs with h
      · have := listMax_le (f := fun a : List Bool => (encBits a).length) fun u hu => by
          have := (prefilterFrames_sound h).2 u hu
          simp only [encBits_apply]
          omega
        omega
      · simp only [listMax, List.map_nil, List.foldr_nil]
        omega)
  exact ⟨D4, h2_D3.trans hD3_D4, dec_lift hD3_D4 hpreW, hsafeWsW.of_enc_eq fun q =>
    congrArg (encList encRAMWriteEntry) (by
      dsimp only [Function.comp_apply, decSafeWrites]
      split_ifs <;> rfl)⟩

/-- Multi-tape Turing-machine time and space bound `O(|encDecSnapIn q| + (|raw| + 1) *
(decSnapW q) ^ D)` (`2 ≤ D`) for `decodeFlatSparseSnap`. Since `encDecSnapIn` encodes `q.regs`
and `q.w` in binary via `encNat` while `decSnapW` is linear in their numeric values, `decSnapT`
is pseudo-polynomial in `q.regs` and `q.w` (exponential in `|encDecSnapIn q|`) and polynomial of
degree `D ≥ 2` in `q.maxPC.size`; it is quasilinear in `|raw|` in the regime
`q.maxPC.size, q.regs, q.w = polylog(|raw|)` (e.g., fixed-program Word RAM at logarithmic word
width). -/
theorem computableInO_decodeFlatSparseSnap :
    ∃ D : ℕ, 2 ≤ D ∧
      DecComp (fun q => decodeFlatSparseSnap q.maxPC q.regs q.w q.raw)
        (encOption encFlatSparseSnap) D := by
  obtain ⟨D2, h2_D2, hhdr⟩ := dec_hdr_inO
  obtain ⟨D4, _, hpreW, hsafeWsW⟩ := dec_safeWrites_inO
  obtain ⟨_, hwf0⟩ := computableInO_checkWritesWF
  have hel : ∀ q (e : RAMWriteEntry), e ∈ decSafeWrites q →
      (encRAMWriteEntry e).length ≤ 16 * decSnapW q := fun q e he => by
    dsimp only [decSafeWrites] at he
    split_ifs at he with h
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp he
      have := (prefilterFrames_sound h).2 u hu
      have := length_encRAMWriteEntry_decode_le u
      unfold decSnapW
      omega
    · simp at he
  have hlen : ∀ q, (decSafeWrites q).length ≤ q.raw.length := fun q => by
    dsimp only [decSafeWrites]
    split_ifs with h
    · simpa using (prefilterFrames_sound h).1
    · exact Nat.zero_le _
  obtain ⟨D5, hD4_D5, hwfW⟩ :=
    dec_comp_pow (f := fun p : ℕ × List RAMWriteEntry => checkWritesWF p.1 p.2)
      (C := 20) (K_l := 35) (c_l := 4) (by omega) (by decide) hwf0
      (dec_prod (dec_w (D := max D2 D4)) (dec_lift (le_max_right D2 D4) hsafeWsW))
      (fun q => Nat.add_le_add_left (Nat.mul_le_mul_right _ (by
        dsimp only
        have := hlen q
        omega)) _)
      (fun q => by
        rw [length_encProd]
        dsimp only
        have hl := encList_le_raw_mul_W encRAMWriteEntry (M := 16) q _ (hlen q) (hel q)
        have hwl : (encNat q.w).length ≤ decSnapW q :=
          (length_encNat_le_self _).trans ((decSnapW_w_le q).trans' (Nat.le_succ _))
        nlinarith)
      (fun q => by
        dsimp only
        have := listMax_le (hel q)
        have := (Nat.size_le_self q.w).trans ((decSnapW_w_le q).trans' (Nat.le_succ _))
        have := decSnapW_pos q
        omega)
  have hD2_D5 : D2 ≤ D5 := (le_max_left _ _).trans hD4_D5
  have hD4_D5' : D4 ≤ D5 := (le_max_right _ _).trans hD4_D5
  have hhdr5 := dec_lift hD2_D5 hhdr
  have hsnapW := weaken_same (T' := decSnapT D5)
    (encFlatSparseSnap_mk_inO (encDecHdrOutput_pc_inO.comp_linear hhdr5)
      (encDecHdrOutput_regs_inO.comp_linear hhdr5)
      (dec_lift hD4_D5' hsafeWsW)) 8 fun _ => by omega
  have hallOk := weaken_same (T' := decSnapT D5)
    (((encDecHdrOutput_ok_inO.comp_linear hhdr5).and' (dec_lift hD4_D5' hpreW)).and' hwfW)
    8 fun _ => by omega
  have hfin := dec_ite hallOk
    ((ComputableInDegree.optionSome (enc₁ := encFlatSparseSnap)
      (enc := encOption encFlatSparseSnap)).inO_one.comp_linear hsnapW)
    (dec_const none D5)
  refine ⟨D5, h2_D2.trans hD2_D5, hfin.of_enc_eq fun q => congrArg (encOption encFlatSparseSnap) (by
    simp only [decodeFlatSparseSnap, Function.comp_apply, decSafeWrites, decHdrResult, decHdrEval]
    have h1_def : (decide ((undelimit q.raw).length ≤ q.maxPC.size) &&
        decide ((undelimit (dropDelimited q.raw)).length ≤ q.regs * (2 * q.w + 1) + 4)) =
        decHdrLenOk q := rfl
    rw [h1_def]
    by_cases h1 : decHdrLenOk q = true
    · by_cases h3 : prefilterFrames (3 * q.w + 2) q.raw.length
          (dropDelimited (dropDelimited q.raw)) = true
      · by_cases hwf : checkWritesWF q.w
            ((frames (dropDelimited (dropDelimited q.raw))).map decodeRAMWriteEntry) = true <;>
          simp [h1, h3, hwf]
      · simp [h1, h3]
    · simp [h1])⟩

end DecoderComplexity

/-- Concrete scaling check for `decSnapW` and `decSnapT`: on a valid empty snapshot with word width
`w = 2 ^ n`, `q.raw` has length `2` and `encDecSnapIn q` has length `2 * n + 8`, yet `decSnapW q`
grows linearly in `2 ^ n` (so `decSnapT D q` is exponential in `|encDecSnapIn q|`), and at
`raw = []` the `+ 1` factor in `q.raw.length + 1` keeps `decSnapT D q ≥ (decSnapW q) ^ D > 0`. -/
private example (n r w D : ℕ) (hD : 2 ≤ D) :
    let s₀ : FlatSparseSnap := ⟨0, [], []⟩
    let q : DecSnapInput := ⟨⟨0, 0⟩, 2 ^ n, encFlatSparseSnap s₀⟩
    let qEmpty : DecSnapInput := ⟨⟨0, r⟩, w, []⟩
    decodeFlatSparseSnap q.maxPC q.regs q.w q.raw = some s₀ ∧
      q.raw.length = 2 ∧
      (encDecSnapIn q).length = 2 * n + 8 ∧
      2 ^ n < decSnapW q ∧
      (2 ^ n) ^ D < decSnapT D q ∧
      r + w < decSnapW qEmpty ∧
      (decSnapW qEmpty) ^ D ≤ decSnapT D qEmpty := by
  intro s₀ q qEmpty
  have hdec : decodeFlatSparseSnap q.maxPC q.regs q.w q.raw = some s₀ :=
    decodeFlatSparseSnap_enc s₀ (Nat.le_refl 0) rfl
      { regs_fit := fun i => Fin.elim0 i
        writes_sorted := rfl
        addr_fit := fun _ h => by cases h
        val_fit := fun _ h => by cases h }
  have hraw : (encFlatSparseSnap s₀).length = 2 := by
    rw [encFlatSparseSnap_apply, encFlatSparseSnapFields, encProd_apply, encProd_apply]
    rfl
  have hsz : (2 ^ n).size = n + 1 :=
    Nat.le_antisymm (Nat.size_le.mpr (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self n)))
      (Nat.lt_size.mpr (Nat.le_refl _))
  have henc : (encDecSnapIn q).length = 2 * n + 8 := by
    simp only [encDecSnapIn_apply, encDecSnapInFields, length_encProd, encDecSnapBounds_apply,
      encDecSnapBoundsFields, length_encNat_eq_size, encBits_apply, q, hraw, Nat.size_zero, hsz]
    omega
  have hW : 2 ^ n < decSnapW q := by
    dsimp only [decSnapW, DecSnapInput.maxPC, DecSnapInput.regs, q]
    omega
  have hpow : (2 ^ n) ^ D < (decSnapW q) ^ D := Nat.pow_lt_pow_left hW (by omega)
  have hT : (2 ^ n) ^ D < decSnapT D q := by
    unfold decSnapT
    have hmul : (decSnapW q) ^ D ≤ (q.raw.length + 1) * (decSnapW q) ^ D :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    omega
  have hWe : r + w < decSnapW qEmpty := by
    dsimp only [decSnapW, DecSnapInput.maxPC, DecSnapInput.regs, qEmpty]
    omega
  have hTe : (decSnapW qEmpty) ^ D ≤ decSnapT D qEmpty := by
    simp only [decSnapT, qEmpty, List.length_nil, zero_add, one_mul]
    exact Nat.le_add_left _ _
  exact ⟨hdec, hraw, henc, hW, hT, hWe, hTe⟩

end Cslib.WordRAM
