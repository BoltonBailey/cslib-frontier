/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.Dynamic.Spec
public import CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.Prog
public import CslibFrontier.DataStructure.Memory.TripleFrame
import CslibFrontier.Computability.WordRAM.Realization.ForRangeFold
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop

/-!
# Small-Capacity Deterministic Flat Bit-Packed Dictionary for the `k`-Kick Tree Track

This module is an **intermediate regime step toward `#5186`**, providing the deterministic
small-capacity (`nMax < 2 ^ bMin`) regime for the `k`-kick tree dynamic dictionary track; the
large-capacity quotiented `k`-kick tree of [BenderFarachColtonKuszmaulKuszmaulLiu2022] and
top-level regime dispatch remain open under `#5186`.

The construction in this file is **original** (a local formalization fallback for capacities below
the asymptotic quotienting threshold `2 ^ bMin`): active `(key, val)` pairs occupy a dense prefix
`[0, len)` (`len = s.mem base ≤ nMax`) over the unquotiented
`CslibFrontier/DataStructure/Dictionary/WordRAM/KickTree/Layout.lean` layout
`mkKickTreeParams w nMax U V k 1 0 false` (`hSpace = 1`, `cMeta = 0`, `quotiented = false`).
Slot probing reuses `querySlotGenProg` and swap-compacted deletion reuses
`popUnindexedSlotGenProg` from `CslibFrontier/DataStructure/Dictionary/WordRAM/KickTree/Prog.lean`.
Under `nMax < 2 ^ bMin`, the word footprint fits within `kickTreeWords (bMin + 7) 15 U V w k nMax`
(`totalSpace_smallParams_le_kickTreeWords`), and the certified width-free Word-RAM realization
(`realizes_smallOpGen`, `work = 0`, `¬ReadsWidth`) combined with `smallOpProg_spec` executes every
`query`, `insert`, and `delete` deterministically with failure probability `0` and
`O(nMax + 1)` (`≤ 6 * nMax + 48` memory units) Word-RAM cost.

### Relation to `SuccinctWhp`'s small-regime fallback

The library already contains a deterministic small-regime flat bit-packed dictionary for
`Dynamic.spec U V nMax` in `CslibFrontier/DataStructure/Dictionary/SuccinctWhpFallback.lean`
(`SmallDictState`, `ValidSmallState`, `smallQuery`, `smallInsert`, `smallDelete`),
`CslibFrontier/DataStructure/Dictionary/SuccinctWhpParams.lean` (`smallSpaceWhp`),
`CslibFrontier/DataStructure/Dictionary/WordRAM/SuccinctWhpLayout.lean` (`SmallMemRep`,
`WhpCoreParams`), and
`CslibFrontier/DataStructure/Dictionary/WordRAM/SuccinctWhpSmallCsrProg.lean`
(`smallStepOpGenProg`, `encodeOpWhp`). This module does not import or reuse that construction
because `SuccinctWhp`'s fallback is coupled to a 32-word mode header, the 68-word `WhpCoreParams`
tuple, the `whpThreshold c` cutoff, a sparse `n_max`-slot lazy-delete layout scanning all `n_max`
slots via a `present` bit, double-tabulation hash-family imports, and legacy `ValidProg` /
`CostBoundedStep` proofs. Here we instead target the
`CslibFrontier/DataStructure/Dictionary/WordRAM/KickTree/Layout.lean` `KickTreeParams` footprint
(sharing `totalSpace_le_kickTreeWords_of_quotBits_le`, `querySlotGenProg`, and
`popUnindexedSlotGenProg`), maintain a dense swap-compacted `[0, len)` prefix, encode inputs via
`word_enc_structure`, and verify correctness and memory framing with `Memory.FramedTriple`.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.smallParams`: unquotiented `KickTreeParams`
  configuration (`hSpace = 1`, `cMeta = 0`, `quotiented = false`).
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.SmallDictRep`: concrete flat-array memory
  representation invariant linking `Dictionary.State U` to
  `[base, base + totalSpace (smallParams ...))`.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.SmallOpInput`, `encSmallOpInput`,
  `mkSmallOpInput`, `SmallOpSafe`, `smallOpGenProg`: `word_enc_structure`-encoded input record,
  direct operation input constructor, safety domain, and parameter-free `Memory.Prog` dictionary
  dispatch subroutine.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.kickEnv_smallParams`: `KickEnv` certificate for
  `smallParams U V w k nMax`.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.totalSpace_smallParams_le_kickTreeWords`:
  `totalSpace (smallParams U V w k nMax) ≤ kickTreeWords (bMin + 7) 15 U V w k nMax` whenever
  `nMax < 2 ^ bMin`.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.smallDictRep_init`: zeroed memory represents
  `Dictionary.empty U`.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.realizes_smallOpGen`: uniform parameter-free
  `Realizes .exact` (`¬ReadsWidth`, zero auxiliary work) certificate for `smallOpGenProg`.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.smallOpProg_spec`: end-to-end
  `Memory.FramedTriple` functional correctness, `SmallOpSafe`, admissibility, framing on
  `Set.Ico base (base + totalSpace (smallParams ...))`, `SmallDictRep` preservation, and
  `6 * nMax + 48` memory-cost bound across `query`, `insert`, and `delete`.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, W. Kuszmaul, and M. Liu,
  *On the Optimal Time/Space Tradeoff for Hash Tables*][BenderFarachColtonKuszmaulKuszmaulLiu2022],
  STOC 2022, pp. 1284–1297 (`arXiv:2111.00602v2`).
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.KickTree

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open scoped Cslib.WordRAM
open Cslib.DataStructure
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.KickTree
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray

/-- Unquotiented `KickTreeParams` configuration for the small-capacity flat bit-packed regime:
`hSpace = 1` (`mem base` stores `activeCount ≤ nMax`), `cMeta = 0`, `quotiented = false`. -/
@[expose] def smallParams (U V w k nMax : ℕ) : KickTreeParams :=
  mkKickTreeParams w nMax U V k 1 0 false

private theorem one_lt_totalSpace_smallParams (U V w k nMax : ℕ) :
    1 < totalSpace (smallParams U V w k nMax) := by
  have : 2 ≤ quotWords (smallParams U V w k nMax) := Nat.le_add_left 2 _
  rw [totalSpace_eq]
  omega

/-- `KickEnv` certificate for `smallParams U V w k nMax`. -/
theorem kickEnv_smallParams {U V w k nMax base : ℕ} (hn : nMax < 2 ^ w)
    (hU : U ≤ 2 ^ w) (hV : V ≤ 2 ^ w)
    (hfit : Fits w (base + totalSpace (smallParams U V w k nMax))) :
    KickEnv (smallParams U V w k nMax) w base := by
  have hw : 0 < w := Nat.pos_of_ne_zero fun h => by
    have := one_lt_totalSpace_smallParams U V w k nMax
    subst h
    change _ < 2 ^ 0 at hfit
    omega
  exact ⟨rfl, hw, Nat.clog_le_of_le_pow hU, Nat.clog_le_of_le_pow hV,
    metaBits_le_of_lt_pow hw hn, hfit⟩

/-- When `nMax < 2 ^ bMin`, `totalSpace (smallParams U V w k nMax)` fits within
`kickTreeWords (bMin + 7) 15 U V w k nMax` for all `U, V, w, k`. -/
theorem totalSpace_smallParams_le_kickTreeWords {bMin U V w k nMax : ℕ}
    (hn : nMax < 2 ^ bMin) :
    totalSpace (smallParams U V w k nMax) ≤
      kickTreeWords (bMin + 7) 15 U V w k nMax := by
  have hkey_le : nMax * keyBits U ≤ nMax * fullQuotBits U nMax + bMin * nMax := by
    rcases Nat.eq_zero_or_pos nMax with rfl | hpos
    · simp
    · have : bucketIndexBits nMax < bMin := Nat.log_lt_of_lt_pow hpos.ne' hn
      have := Nat.mul_le_mul_left nMax (show keyBits U ≤ fullQuotBits U nMax + bMin by
        simp only [fullQuotBits]; omega)
      grind
  simpa [smallParams, mkKickTreeParams] using
    totalSpace_le_kickTreeWords_of_quotBits_le (smallParams U V w k nMax) bMin hkey_le

/-- Concrete flat-array representation invariant on `[base, base + totalSpace (smallParams ...))`:
`mem base = len ≤ nMax` active entries occupy `[0, len)` with `occAt = 1`, pairwise distinct keys
`< U`, bounded values `< V`, `occAt = 0` on `[len, nMax)`, and exact lookup agreement with `dict`.
-/
structure SmallDictRep (U V w k nMax base : ℕ) (dict : Dictionary.State U)
    (mem : ℕ → ℕ) : Prop where
  /-- Active entry count fits within capacity `nMax`. -/
  len_le : mem base ≤ nMax
  /-- Every active slot `< mem base` is marked occupied (`1`). -/
  occ_one : ∀ i < mem base, occAt base (smallParams U V w k nMax) mem i = 1
  /-- Every inactive primary slot `mem base ≤ i < nMax` is marked vacant (`0`). -/
  occ_zero : ∀ i, mem base ≤ i → i < nMax → occAt base (smallParams U V w k nMax) mem i = 0
  /-- Every active slot stores a valid key `< U`. -/
  key_lt : ∀ i < mem base, quotAt base (smallParams U V w k nMax) mem i < U
  /-- Every active slot stores a bounded value `< V`. -/
  val_lt : ∀ i < mem base, valAt base (smallParams U V w k nMax) mem i < V
  /-- Stored keys in `[0, mem base)` are pairwise distinct. -/
  key_inj : ∀ i < mem base, ∀ j < mem base,
    quotAt base (smallParams U V w k nMax) mem i =
      quotAt base (smallParams U V w k nMax) mem j → i = j
  /-- Exact functional correspondence between `dict u` and active slots `[0, mem base)`. -/
  lookup_iff : ∀ (u : Fin U) (v : ℕ),
    dict u = some v ↔ ∃ i < mem base,
      quotAt base (smallParams U V w k nMax) mem i = u.val ∧
      valAt base (smallParams U V w k nMax) mem i = v

/-- Zeroed `[base, base + totalSpace (smallParams ...))` represents `Dictionary.empty U`. -/
theorem smallDictRep_init {U V w k nMax base : ℕ} {mem : ℕ → ℕ} (hw : 0 < w)
    (hz : ∀ a, base ≤ a → a < base + totalSpace (smallParams U V w k nMax) → mem a = 0) :
    SmallDictRep U V w k nMax base (Dictionary.empty U) mem := by
  have hpos := one_lt_totalSpace_smallParams U V w k nMax
  have hb0 : mem base = 0 := hz base le_rfl (by omega)
  have hocc0 := occAt_zero_of_init (smallParams U V w k nMax) hw fun a h1 h2 =>
    hz a (Nat.le_of_add_right_le h1) h2
  refine ⟨by omega, fun _ hi => by omega, fun i _ _ => congrFun hocc0 i,
    fun _ hi => by omega, fun _ hi => by omega, fun _ hi => by omega, fun u v => ?_⟩
  simp [Dictionary.empty, hb0]

private theorem SmallDictRep.putActiveSlot {U V w k nMax base slot v : ℕ}
    {dict : Dictionary.State U} {m m' : ℕ → ℕ} {u : Fin U}
    (hrep : SmallDictRep U V w k nMax base dict m)
    (hsl : slot ≤ m base) (hsl_n : slot < nMax) (hv_lt : v < V)
    (huniq : ∀ j < m base, quotAt base (smallParams U V w k nMax) m j = u.val ↔ j = slot)
    (hbase : m' base = max (m base) (slot + 1))
    (hq : quotAt base (smallParams U V w k nMax) m' =
      Function.update (quotAt base (smallParams U V w k nMax) m) slot u.val)
    (hv : valAt base (smallParams U V w k nMax) m' =
      Function.update (valAt base (smallParams U V w k nMax) m) slot v)
    (ho : occAt base (smallParams U V w k nMax) m' =
      Function.update (occAt base (smallParams U V w k nMax) m) slot 1) :
    SmallDictRep U V w k nMax base (Function.update dict u (some v)) m' := by
  obtain ⟨hlen, ho1, ho0, hk, hvl, hinj, hlk⟩ := hrep
  refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, fun x y => by
    simp only [Function.update_apply, hbase, hq, hv]
    rcases eq_or_ne x u with rfl | hxu
    · exact ⟨fun _ => ⟨slot, by grind⟩, fun ⟨i, _⟩ => by grind⟩
    · simp only [hxu, ↓reduceIte, hlk]
      exact exists_congr fun _ => by grind [Fin.ext_iff]⟩
  all_goals simp only [hbase, hq, hv, ho, Function.update_apply]
  all_goals grind

private theorem SmallDictRep.swapDelete {U V w k nMax base slot : ℕ} {dict : Dictionary.State U}
    {m m' : ℕ → ℕ} {u : Fin U}
    (hrep : SmallDictRep U V w k nMax base dict m)
    (hsl : slot < m base) (hq_sl : quotAt base (smallParams U V w k nMax) m slot = u.val)
    (hbase : m' base = m base - 1)
    (hq : quotAt base (smallParams U V w k nMax) m' =
      Function.update (Function.update (quotAt base (smallParams U V w k nMax) m) slot
        (quotAt base (smallParams U V w k nMax) m (m base - 1))) (m base - 1) 0)
    (hv : valAt base (smallParams U V w k nMax) m' =
      Function.update (Function.update (valAt base (smallParams U V w k nMax) m) slot
        (valAt base (smallParams U V w k nMax) m (m base - 1))) (m base - 1) 0)
    (ho : occAt base (smallParams U V w k nMax) m' =
      Function.update (Function.update (occAt base (smallParams U V w k nMax) m) slot
        (occAt base (smallParams U V w k nMax) m (m base - 1))) (m base - 1) 0) :
    SmallDictRep U V w k nMax base (Function.update dict u none) m' := by
  obtain ⟨hlen, ho1, ho0, hk, hvl, hinj, hlk⟩ := hrep
  refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, fun x y => by
    simp only [Function.update_apply, hbase, hq, hv]
    rcases eq_or_ne x u with rfl | hxu
    · grind
    · simp only [hxu, ↓reduceIte, hlk]
      exact ⟨fun ⟨j, _⟩ => ⟨if j = m base - 1 then slot else j, by grind [Fin.ext_iff]⟩,
        fun ⟨i, _⟩ => ⟨if i = slot then m base - 1 else i, by grind⟩⟩⟩
  all_goals simp only [hbase, hq, hv, ho, Function.update_apply]
  all_goals grind

private structure SmallScanEnv where
  base : ℕ
  uVal : ℕ
  rp : KickRuntimeParams

private word_enc_structure encSmallScanEnv : SmallScanEnv where
  base : wordWords, uVal : wordWords, rp : encKickRuntimeParams

private instance : WordEncoding SmallScanEnv := ⟨14, encSmallScanEnv⟩

private structure SmallScanState where
  found : ℕ
  slot : ℕ
  val : ℕ
deriving DecidableEq, Repr

private word_enc_structure encSmallScanState : SmallScanState where
  found : wordWords, slot : wordWords, val : wordWords

private instance : WordEncoding SmallScanState := ⟨3, encSmallScanState⟩

private def smallScanBodyGenProg (d : (SmallScanEnv × ℕ) × SmallScanState) :
    Memory.Prog SmallScanState := do
  let ((env, idx), st) := d
  let res ← querySlotGenProg ⟨env.rp, env.base, idx, env.uVal⟩
  if st.found = 0 then
    match res with
    | some v => pure ⟨1, idx, v⟩
    | none => pure ⟨0, 0, 0⟩
  else
    pure st

private def SmallScanBodySafe (w : ℕ) (d : (SmallScanEnv × ℕ) × SmallScanState)
    (_ : Memory.State) : Prop :=
  KickEnvGen w d.1.1.rp d.1.1.base ∧ d.1.2 < d.1.1.rp.nMax

private theorem realizes_smallScanBodyGen :
    Realizes .exact smallScanBodyGenProg WordEncoding.encode WordEncoding.encode
      SmallScanBodySafe (fun _ _ => 0) := by
  unfold smallScanBodyGenProg
  realize [realizes_querySlotGen]
  all_goals obtain ⟨henv, hidx⟩ := h
  all_goals first | exact henv | exact hidx | exact fits_one_of_env henv

/-- Input record for `smallOpGenProg` (`tag`: `0` = `query`, `1` = `insert`, `2` = `delete`). -/
structure SmallOpInput where
  /-- Base word address of the table. -/
  base : ℕ
  /-- Operation tag (`0` = `query`, `1` = `insert`, `2` = `delete`). -/
  tag : ℕ
  /-- Raw key `u.val`. -/
  uVal : ℕ
  /-- Value argument (`v` for `insert`, `0` otherwise). -/
  vVal : ℕ
  /-- Runtime layout parameters. -/
  rp : KickRuntimeParams

/-- Faithful 16-word encoding of `SmallOpInput`. -/
word_enc_structure encSmallOpInput : SmallOpInput where
  base : wordWords, tag : wordWords, uVal : wordWords, vVal : wordWords, rp : encKickRuntimeParams

instance : WordEncoding SmallOpInput := ⟨16, encSmallOpInput⟩

private structure SmallInsertArgs where
  base : ℕ
  len : ℕ
  uVal : ℕ
  vVal : ℕ
  found : ℕ
  slot : ℕ
  rp : KickRuntimeParams

private word_enc_structure encSmallInsertArgs : SmallInsertArgs where
  base : wordWords, len : wordWords, uVal : wordWords, vVal : wordWords,
  found : wordWords, slot : wordWords, rp : encKickRuntimeParams

private instance : WordEncoding SmallInsertArgs := ⟨18, encSmallInsertArgs⟩

private def smallInsertBranchGenProg (d : SmallInsertArgs) : Memory.Prog (Option ℕ) :=
  if d.found = 0 then do
    writePackedGenProg ((((d.base, d.rp.offQuot), (d.rp.quotBits, d.rp.w)), d.len), d.uVal)
    writePackedGenProg ((((d.base, d.rp.offVal), (d.rp.valBits, d.rp.w)), d.len), d.vVal)
    writePackedGenProg ((((d.base, d.rp.offOcc), (1, d.rp.w)), d.len), 1)
    Memory.write d.base (d.len + 1)
    pure none
  else do
    writePackedGenProg ((((d.base, d.rp.offVal), (d.rp.valBits, d.rp.w)), d.slot), d.vVal)
    pure none

private def SmallInsertBranchSafe (w' : ℕ) (d : SmallInsertArgs) (_ : Memory.State) : Prop :=
  KickEnvGen w' d.rp d.base ∧
    Fits w' d.rp.nMax ∧
    d.len ≤ d.rp.nMax ∧
    (d.found = 0 → d.len < d.rp.nMax) ∧
    (d.found ≠ 0 → d.slot < d.len)

private theorem realizes_smallInsertBranchGen :
    Realizes .exact smallInsertBranchGenProg
      (WordEncoding.encode (α := SmallInsertArgs))
      (WordEncoding.encode (α := Option ℕ))
      SmallInsertBranchSafe
      (fun _ _ => 0) := by
  unfold smallInsertBranchGenProg
  realize [realizes_writePackedGen]
  all_goals obtain ⟨henv, hn_fit, hlen_le, hins_lt, hfnd_lt⟩ := h
  · exact readPacked_quot_safe henv (hins_lt hc)
  · exact readPacked_val_safe henv (hins_lt hc)
  · exact fits_one_of_env henv
  · exact readPacked_occ_safe henv (hins_lt hc)
  · exact hn_fit.of_le (Nat.succ_le_of_lt (hins_lt hc))
  · exact readPacked_val_safe henv (lt_of_lt_of_le (hfnd_lt hc) hlen_le)

private structure SmallDeleteArgs where
  base : ℕ
  len : ℕ
  found : ℕ
  slot : ℕ
  rp : KickRuntimeParams

private word_enc_structure encSmallDeleteArgs : SmallDeleteArgs where
  base : wordWords, len : wordWords, found : wordWords, slot : wordWords, rp : encKickRuntimeParams

private instance : WordEncoding SmallDeleteArgs := ⟨16, encSmallDeleteArgs⟩

private def smallDeleteBranchGenProg (d : SmallDeleteArgs) : Memory.Prog (Option ℕ) :=
  if d.found = 0 then
    pure none
  else do
    let lastIdx ← pure (d.len - 1)
    let _ ← popUnindexedSlotGenProg ⟨d.rp, d.base, d.slot, lastIdx⟩
    Memory.write d.base lastIdx
    pure none

private def SmallDeleteBranchSafe (w : ℕ) (d : SmallDeleteArgs) (_ : Memory.State) : Prop :=
  KickEnvGen w d.rp d.base ∧
    Fits w d.rp.nMax ∧
    d.len ≤ d.rp.nMax ∧
    (d.found ≠ 0 → d.slot < d.len ∧ 1 ≤ d.len)

private theorem realizes_smallDeleteBranchGen :
    Realizes .exact smallDeleteBranchGenProg
      (WordEncoding.encode (α := SmallDeleteArgs))
      (WordEncoding.encode (α := Option ℕ))
      SmallDeleteBranchSafe
      (fun _ _ => 0) := by
  unfold smallDeleteBranchGenProg
  realize [realizes_popUnindexedSlotGen]
  all_goals obtain ⟨henv, hn_fit, hlen_le, hfnd_lt⟩ := h
  all_goals first
    | exact henv
    | (have ⟨hsl, h1l⟩ := hfnd_lt (by assumption)
       omega)

/-- Parameter-free `Memory.Prog` implementing `query` (`tag = 0`), `insert` (`tag = 1`, overwriting
in place when found or appending at `len` when absent), and `delete` (`tag = 2`, swap-compacting via
`popUnindexedSlotGenProg`). -/
def smallOpGenProg (d : SmallOpInput) : Memory.Prog (Option ℕ) := do
  let len ← Memory.read d.base
  let scan ← forRangeFoldProg smallScanBodyGenProg ⟨d.base, d.uVal, d.rp⟩ len ⟨0, 0, 0⟩
  if d.tag = 0 then
    if scan.found = 0 then
      pure none
    else
      pure (some scan.val)
  else if d.tag = 1 then
    smallInsertBranchGenProg ⟨d.base, len, d.uVal, d.vVal, scan.found, scan.slot, d.rp⟩
  else
    smallDeleteBranchGenProg ⟨d.base, len, scan.found, scan.slot, d.rp⟩

/-- Construct a `SmallOpInput` for `o : Dynamic.Op U` at `base` with parameters `p`. Uses the same
`0`/`1`/`2` (`query`/`insert`/`delete`) tag convention as `SuccinctWhp.encodeOpWhp`, without
importing `SuccinctWhp`'s tuple encoding or hash-family stack. -/
@[expose] def mkSmallOpInput {U : ℕ} (base : ℕ) (p : KickTreeParams) (o : Dynamic.Op U) :
    SmallOpInput :=
  { base := base
    tag := match o with
      | .query _ => 0
      | .insert _ _ => 1
      | .delete _ => 2
    uVal := match o with
      | .query u => u.val
      | .insert u _ => u.val
      | .delete u => u.val
    vVal := match o with
      | .query _ => 0
      | .insert _ v => v
      | .delete _ => 0
    rp := mkKickRuntimeParams p }

/-- Safety domain for `smallOpGenProg`. -/
def SmallOpSafe (w : ℕ) (d : SmallOpInput) (s : Memory.State) : Prop :=
  let len := s.mem d.base
  let scan := (Memory.spec 0).clientResult s
    (forRangeFoldProg smallScanBodyGenProg ⟨d.base, d.uVal, d.rp⟩ len ⟨0, 0, 0⟩)
  KickEnvGen w d.rp d.base ∧
    Fits w d.rp.nMax ∧
    len ≤ d.rp.nMax ∧
    forRangeFoldSafe smallScanBodyGenProg SmallScanBodySafe w
      ⟨d.base, d.uVal, d.rp⟩ len ⟨0, 0, 0⟩ s ∧
    (d.tag = 1 → scan.found = 0 → len < d.rp.nMax) ∧
    (scan.found ≠ 0 → scan.slot < len ∧ 1 ≤ len)

/-- Uniform `Realizes .exact` (`¬ReadsWidth`, zero auxiliary work) certificate for
`smallOpGenProg`. Combined with `smallOpProg_spec`'s `6 * nMax + 48` memory-cost bound, every
dictionary operation executes in `O(nMax + 1)` deterministic Word-RAM instructions with failure
probability `0`. -/
theorem realizes_smallOpGen :
    Realizes .exact smallOpGenProg
      (WordEncoding.encode (α := SmallOpInput))
      (WordEncoding.encode (α := Option ℕ))
      SmallOpSafe
      (fun _ _ => 0) := by
  have hscan := realizes_forRangeFoldProg realizes_smallScanBodyGen fun ⟨⟨env, idx⟩, _⟩ s => by
    simpa only [smallScanBodyGenProg, memoryCost_bind'] using Nat.le_add_right_of_le
      (one_le_memoryCost_querySlotGenProg ⟨env.rp, env.base, idx, env.uVal⟩ s)
  unfold smallOpGenProg
  realize [hscan, realizes_smallInsertBranchGen, realizes_smallDeleteBranchGen]
  all_goals obtain ⟨henv, hn_fit, hlen_le, hiter, hins_lt, hfnd_lt⟩ := h
  all_goals first
    | exact hiter
    | exact fits_one_of_env henv
    | exact ⟨henv, hn_fit, hlen_le, hfnd_lt⟩
    | exact ⟨henv, hn_fit, hlen_le, hins_lt (by assumption), fun hne => (hfnd_lt hne).1⟩

private theorem writePacked_small_bind {U V w k nMax base offset N kb idx val c : ℕ}
    {α : Type} {s : Memory.State} {cont : Unit → Memory.Prog α} {Q : α → Memory.State → Prop}
    (hw : 0 < w) (hkb : kb ≤ w) (hidx : idx < N) (hwf : Memory.WellFormed w s)
    (ha : base + totalSpace (smallParams U V w k nMax) ≤ s.frontier)
    (hle : offset + packedWords N kb w ≤ totalSpace (smallParams U V w k nMax))
    (hk : Memory.WellFormed w ⟨writePacked (base + offset) kb w s.mem idx val, s.frontier⟩ →
      Memory.FramedTriple w ⟨writePacked (base + offset) kb w s.mem idx val, s.frontier⟩
        (cont ()) c (Set.Ico base (base + totalSpace (smallParams U V w k nMax))) Q) :
    Memory.FramedTriple w s (writePackedGenProg ((((base, offset), (kb, w)), idx), val) >>= cont)
      (4 + c) (Set.Ico base (base + totalSpace (smallParams U V w k nMax))) Q :=
  (framedTriple_writePackedGen hw hkb hidx hwf (by omega)
    fun _ ⟨h1, h2⟩ => ⟨by omega, by omega⟩).call_eq subset_rfl
    (hk ⟨hwf.frontier_fits, writePacked_lt_two_pow hkb hwf.mem_fits idx val⟩)

private theorem writeBase_small_ft {U V w k nMax base newLen fr : ℕ} {s : Memory.State}
    {dict' : Dictionary.State U} (hw : 0 < w) (hfr : s.frontier = fr)
    (ha : base + totalSpace (smallParams U V w k nMax) ≤ fr) (hfit : Fits w newLen)
    (hrep : ∀ m', m' base = newLen →
      quotAt base (smallParams U V w k nMax) m' = quotAt base (smallParams U V w k nMax) s.mem →
      valAt base (smallParams U V w k nMax) m' = valAt base (smallParams U V w k nMax) s.mem →
      occAt base (smallParams U V w k nMax) m' = occAt base (smallParams U V w k nMax) s.mem →
      SmallDictRep U V w k nMax base dict' m') :
    Memory.FramedTriple w s (Memory.write base newLen >>= fun _ => pure (none : Option ℕ)) 1
      (Set.Ico base (base + totalSpace (smallParams U V w k nMax)))
      fun res s' => s'.frontier = fr ∧ SmallDictRep U V w k nMax base dict' s'.mem ∧
        res = none := by
  have hpos := one_lt_totalSpace_smallParams U V w k nMax
  obtain ⟨hq, hv, ho, _⟩ := arrays_congr_of_eq_on (base := base) (smallParams U V w k nMax) hw
    fun _ ha1 _ => Function.update_of_ne (Nat.ne_of_gt (Nat.lt_of_succ_le ha1)) newLen s.mem
  exact .write_bind_of_mem (by omega) hfit ⟨le_rfl, by omega⟩
    (.pure ⟨hfr, hrep _ (Function.update_self _ _ _) hq hv ho, rfl⟩)

private theorem smallScanIter_spec {U V w k nMax base : ℕ} {dict : Dictionary.State U}
    (u : Fin U) {s : Memory.State} (henv : KickEnv (smallParams U V w k nMax) w base)
    (ha : base + totalSpace (smallParams U V w k nMax) ≤ s.frontier)
    (hrep : SmallDictRep U V w k nMax base dict s.mem) :
    let p := smallParams U V w k nMax
    let env : SmallScanEnv := ⟨base, u.val, mkKickRuntimeParams p⟩
    forRangeFoldSafe smallScanBodyGenProg SmallScanBodySafe w env (s.mem base) ⟨0, 0, 0⟩ s ∧
      Memory.FramedTriple w s (forRangeFoldProg smallScanBodyGenProg env (s.mem base) ⟨0, 0, 0⟩)
        (6 * s.mem base) ∅ fun scan t => s = t ∧
          ((scan.found = 0 ∧ dict u = none) ∨
            (scan.found = 1 ∧ scan.slot < s.mem base ∧
              quotAt base p s.mem scan.slot = u.val ∧ dict u = some scan.val)) := by
  set p := smallParams U V w k nMax
  have ⟨_, hw, _⟩ := henv
  refine forRangeFoldProg_framed (c := 6) (S := ∅)
    (fun i st t => s = t ∧ ((st.found = 0 ∧ ∀ j < i, quotAt base p s.mem j ≠ u.val) ∨
      (st.found = 1 ∧ st.slot < i ∧ quotAt base p s.mem st.slot = u.val ∧
        valAt base p s.mem st.slot = st.val)))
    ⟨rfl, .inl ⟨rfl, fun _ _ => by omega⟩⟩ (fun i hi st _ ⟨rfl, hcases⟩ _ => by
      have hi_lt := hi.trans_le hrep.len_le
      obtain ⟨hqs, hqr⟩ := querySlotProg_spec p (base := base) (q := u.val) hi_lt s
      refine ⟨⟨⟨p, rfl, henv⟩, hi_lt⟩, (Memory.FramedTriple.of_readOnly
        (validHistory_querySlotProg (w := w) p rfl hw hi_lt ha) hqs hqr
        (memoryCost_querySlotProg_le p base i u.val s)).call_eq (c₂ := 0) subset_rfl ?_⟩
      simp only [p, hrep.occ_one i hi, Nat.one_ne_zero, ↓reduceIte] at hcases ⊢
      split_ifs <;> exact .pure ⟨rfl, by grind⟩)
    fun _ _ ⟨ht, hc⟩ _ => ⟨ht, hc.imp (fun ⟨hf0, _⟩ => ⟨hf0,
      Option.eq_none_iff_forall_ne_some.mpr fun _ h => by grind [hrep.lookup_iff]⟩)
      fun ⟨hf1, hsl, hq, hv⟩ => ⟨hf1, hsl, hq, (hrep.lookup_iff u _).mpr ⟨_, hsl, hq, hv⟩⟩⟩

private theorem SmallDictRep.len_lt_of_valid_insert_none {U V w k nMax base : ℕ}
    {dict : Dictionary.State U} {m : ℕ → ℕ} {u : Fin U} {v : ℕ}
    (hrep : SmallDictRep U V w k nMax base dict m)
    (hval : (Dynamic.spec U V nMax).valid dict (.insert u v)) (hdu : dict u = none) :
    m base < nMax := by
  classical
  refine hval.1.elim (lt_of_eq_of_lt ?_) (by simp only [hdu, Option.isSome_none,
    Bool.false_eq_true, false_implies])
  let keyOf (i : Fin (m base)) : Fin U :=
    ⟨quotAt base (smallParams U V w k nMax) m i.val, hrep.key_lt i.val i.isLt⟩
  have himg : Finset.univ.image keyOf = Dictionary.dom dict := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Dictionary.mem_dom_iff_isSome,
      Option.isSome_iff_exists, hrep.lookup_iff]
    exact ⟨fun ⟨i, hi⟩ => ⟨_, i.val, i.isLt, congrArg Fin.val hi, rfl⟩,
      fun ⟨_, i, hi, hq, _⟩ => ⟨⟨i, hi⟩, Fin.ext hq⟩⟩
  rw [← himg, Finset.card_image_of_injective _ fun i j h =>
    Fin.ext (hrep.key_inj _ i.isLt _ j.isLt (congrArg Fin.val h)), Finset.card_fin]

private theorem smallInsertBranch_spec {U V w k nMax base : ℕ} {dict : Dictionary.State U}
    {u : Fin U} {v : ℕ} {scan : SmallScanState} {s : Memory.State}
    (henv : KickEnv (smallParams U V w k nMax) w base) (hn_fit : Fits w nMax)
    (hwf : Memory.WellFormed w s) (ha : base + totalSpace (smallParams U V w k nMax) ≤ s.frontier)
    (hrep : SmallDictRep U V w k nMax base dict s.mem)
    (hval : (Dynamic.spec U V nMax).valid dict (.insert u v))
    (hscan : (scan.found = 0 ∧ dict u = none) ∨
      (scan.found = 1 ∧ scan.slot < s.mem base ∧
        quotAt base (smallParams U V w k nMax) s.mem scan.slot = u.val ∧
        dict u = some scan.val)) :
    let p := smallParams U V w k nMax
    Memory.FramedTriple w s
      (smallInsertBranchGenProg
        ⟨base, s.mem base, u.val, v, scan.found, scan.slot, mkKickRuntimeParams p⟩)
      13 (Set.Ico base (base + totalSpace p)) fun res s' =>
        s'.frontier = s.frontier ∧
          SmallDictRep U V w k nMax base (Function.update dict u (some v)) s'.mem ∧
          res = none := by
  set p := smallParams U V w k nMax
  obtain ⟨_, hw, hqw, hvw, _, _⟩ := henv
  have hvb : v < 2 ^ valBits V := hval.2.trans_le (Nat.le_pow_clog Nat.one_lt_two V)
  rcases hscan with ⟨hf0, hdu⟩ | ⟨hf1, hsl, hq_sl, _⟩
  · simp only [smallInsertBranchGenProg, mkKickRuntimeParams, hf0, ↓reduceIte]
    have hlt := hrep.len_lt_of_valid_insert_none hval hdu
    refine writePacked_small_bind (c := 9) hw hqw hlt hwf ha (quot_end_le_totalSpace p) fun hwf1 =>
      writePacked_small_bind (c := 5) hw hvw hlt hwf1 ha (val_end_le_totalSpace p) fun hwf2 =>
      writePacked_small_bind (c := 1) hw hw (slot_lt_occLen hlt) hwf2 ha (occ_end_le_totalSpace p)
        fun _ => writeBase_small_ft hw rfl ha (lt_of_le_of_lt hlt hn_fit) fun _ hb hq4 hv4 ho4 => ?_
    obtain ⟨hq1, hv1, ho1, _⟩ := writeQuotMem_effects (base := base) p hw s.mem hlt
      (u.isLt.trans_le (Nat.le_pow_clog Nat.one_lt_two U))
    let m1 := writeQuotMem base p s.mem (s.mem base) u.val
    obtain ⟨hq2, hv2, ho2, _⟩ := writeValMem_effects (base := base) p hw m1 hlt hvb
    obtain ⟨hq3, hv3, ho3, _⟩ := writeOccMem_effects (base := base) p hw
      (writeValMem base p m1 _ v) (slot_lt_occLen hlt) Nat.one_lt_two
    exact hrep.putActiveSlot le_rfl hlt hval.2
      (fun j hj => ⟨fun hq =>
          (nomatch hdu.symm.trans ((hrep.lookup_iff u _).mpr ⟨j, hj, hq, rfl⟩)),
        fun h => absurd h hj.ne⟩)
      (by omega) (hq4.trans (hq3.trans (hq2.trans hq1))) (hv4.trans (hv3.trans (hv1 ▸ hv2)))
      (ho4.trans ((ho2.trans ho1) ▸ ho3))
  · simp only [smallInsertBranchGenProg, mkKickRuntimeParams, hf1, Nat.one_ne_zero, ↓reduceIte]
    have hsl_n := hsl.trans_le hrep.len_le
    obtain ⟨hq, hv, ho, _, _, hout⟩ := writeValMem_effects (base := base) p hw s.mem hsl_n hvb
    exact writePacked_small_bind (c := 9) hw hvw hsl_n hwf ha (val_end_le_totalSpace p) fun _ =>
      .pure ⟨rfl, hrep.putActiveSlot hsl.le hsl_n hval.2
        (fun j hj => ⟨fun hqj => hrep.key_inj j hj _ hsl (hqj.trans hq_sl.symm),
          fun h => h ▸ hq_sl⟩)
        ((hout base fun h => Nat.not_lt_of_ge h.1 (Nat.lt_add_of_pos_right
          (Nat.add_pos_left Nat.one_pos _))).trans (Nat.max_eq_left hsl).symm)
        (hq.trans (hq_sl ▸ (Function.update_eq_self scan.slot (quotAt base p s.mem)).symm)) hv
        (ho.trans (by rw [← hrep.occ_one _ hsl, Function.update_eq_self])), rfl⟩

/-- End-to-end `Memory.FramedTriple` specification for `smallOpGenProg` across `query`, `insert`,
and `delete`: proves `SmallOpSafe` (for `realizes_smallOpGen`), admissibility, memory framing on
`Set.Ico base (base + totalSpace (smallParams ...))`, frontier preservation, `SmallDictRep`
preservation, exact return values, and the `6 * nMax + 48` memory-cost bound. -/
theorem smallOpProg_spec {U V w k nMax base : ℕ} {dict : Dictionary.State U} (o : Dynamic.Op U)
    {s : Memory.State} (hn : nMax < 2 ^ w) (hU : U ≤ 2 ^ w) (hV : V ≤ 2 ^ w)
    (hwf : Memory.WellFormed w s)
    (ha : base + totalSpace (smallParams U V w k nMax) ≤ s.frontier)
    (hrep : SmallDictRep U V w k nMax base dict s.mem)
    (hval : (Dynamic.spec U V nMax).valid dict o) :
    let p := smallParams U V w k nMax
    let d := mkSmallOpInput base p o
    SmallOpSafe w d s ∧
      Memory.FramedTriple w s (smallOpGenProg d) (6 * nMax + 48)
        (Set.Ico base (base + totalSpace p)) fun res s' =>
          s'.frontier = s.frontier ∧
            SmallDictRep U V w k nMax base (Dynamic.step dict o).1 s'.mem ∧
            match o with
            | .query u => res = dict u
            | .insert _ _ => res = none
            | .delete _ => res = none := by
  set p := smallParams U V w k nMax
  have hpos : 1 < totalSpace p := one_lt_totalSpace_smallParams U V w k nMax
  have henv : KickEnv p w base := kickEnv_smallParams hn hU hV (lt_of_le_of_lt ha hwf.frontier_fits)
  have ⟨⟨_, hw, _⟩, hlen_le⟩ := And.intro henv hrep.len_le
  let key : Fin U := match (generalizing := false) o with | .query u | .insert u _ | .delete u => u
  obtain ⟨hsafe_sc, hft_sc⟩ := smallScanIter_spec key henv ha hrep
  obtain ⟨scan, _, hsc_res, _, hft_eq, _, rfl, hscan⟩ := hft_sc.exists_eq
  dsimp only [SmallOpSafe, smallOpGenProg]
  simp only [show (mkSmallOpInput base p o).uVal = key.val by cases o <;> rfl]
  simp only [mkSmallOpInput, p, hsc_res]
  refine ⟨⟨⟨p, rfl, henv⟩, hn, hlen_le, hsafe_sc, fun ht hf0 => ?_, fun _ => by grind⟩,
    Memory.FramedTriple.mono (.read_bind (c := 6 * s.mem base + 47) (by omega)
      (hft_eq.call_eq (c₂ := 47) (Set.empty_subset _) ?_)) (by omega) fun _ _ => id⟩
  · cases o <;> first | exact hrep.len_lt_of_valid_insert_none hval (by grind) | cases ht
  cases o with
  | query u =>
    simp only [key, ↓reduceIte] at hscan ⊢
    framed_walk <;> exact ⟨rfl, hrep, by grind⟩
  | insert u v =>
    simp only [key, Nat.one_ne_zero, ↓reduceIte] at hscan ⊢
    exact (smallInsertBranch_spec henv hn hwf ha hrep hval hscan).mono (by omega) fun _ _ => id
  | delete u =>
    simp only [key, smallDeleteBranchGenProg, (by decide : 2 ≠ 0), (by decide : 2 ≠ 1),
      ↓reduceIte, pure_bind] at hscan ⊢
    rcases hscan with ⟨hf0, hdu⟩ | ⟨hf1, hsl, hq_sl, _⟩
    · rw [ite_eq_left hf0]
      exact .pure ⟨rfl, (hdu ▸ Function.update_eq_self u dict).symm ▸ hrep, rfl⟩
    · simp only [hf1, Nat.one_ne_zero, ↓reduceIte]
      have hlast : s.mem base - 1 < nMax := by omega
      obtain ⟨_, hfr, hout, hqp, hvp, _, hop, _⟩ :=
        popUnindexedSlotProg_spec p hw (base := base) (hsl.trans_le hlen_le) hlast s
      exact Memory.FramedTriple.call_eq (c₁ := 46) (c₂ := 1)
        (memoryCost_popUnindexedSlotProg p base scan.slot (s.mem base - 1) s ▸
          Memory.FramedTriple.of_realization (S := Set.Ico base (base + totalSpace p))
            (validHistory_popUnindexedSlotProg p henv (hsl.trans_le hlen_le) hlast hwf ha) hfr
            fun a hne => not_not.mp fun hS => hne (hout a fun ⟨h1, h2⟩ => hS ⟨by omega, h2⟩))
        subset_rfl (writeBase_small_ft hw hfr ha (lt_trans hlast hn) fun _ hb hq hv ho =>
          hrep.swapDelete hsl hq_sl hb (hq.trans hqp) (hv.trans hvp) (ho.trans hop))

end Cslib.DataStructure.Dictionary.WordRAM.KickTree
