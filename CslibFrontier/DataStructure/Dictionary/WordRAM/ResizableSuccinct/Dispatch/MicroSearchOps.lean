/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinct.Dispatch.TailSlabOps
import CslibFrontier.Computability.WordRAM.Realization.Wire
import CslibFrontier.Tactic.ValidProg

/-!
# Compacted Doubly-Linked Micro-Chains, Two-Phase Bucket Search, and Lookup in `Memory.Prog`

This module implements the compacted `LocalMeta` doubly-linked chain primitives, Phase 1
micro-chain search, Phase 2 overflow search, combined two-phase bucket search, and lookup body in
`Memory.Prog` (`¬ReadsWidth`, certified via `by realize`, `RealizesBounded.while₀`, and
`RealizesBounded.iterate₀`), coupling every operation via `FixedCoupled` to the fixed-capacity
reference operations in `SuccinctMicroChain.lean`, `SuccinctSearch.lean`, and
`SuccinctChainOps.lean`:
* internal `LocalMeta` accessors and chain updates realizing `compPrependIfIndexedGenProg` and
  `compUnlinkIfIndexedGenProg`: `O(1)` doubly-linked micro-chain updates preserving `FixedCoupled`
  against `prependIfIndexedProg` and `unlinkIfIndexedProg`;
* `compReadPhysQuotGenProg`, `compSearchBucketGenProg`, `compQueryBodyGenProg`: read-only physical
  quotient lookup and two-phase bucket search and lookup (via internal Phase 1 micro-chain and
  Phase 2 overflow subroutines) returning the exact same results as their fixed-capacity
  counterparts on `s_fix`.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct.compPrependIfIndexedGenProg`,
  `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct.compUnlinkIfIndexedGenProg`:
  conditional micro-chain prepend and unlink on compacted `LocalMeta`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct.compReadPhysQuotGenProg`,
  `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct.compSearchBucketGenProg`,
  `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct.compQueryBodyGenProg`:
  compacted physical quotient read, two-phase bucket search, and lookup body.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct.compPrependIfIndexedGenProg_effect`,
  `realizesBounded_compPrependIfIndexedGen`, `validProg_compPrependIfIndexedGen`:
  `FixedCoupled` equivalence to `prependIfIndexedProg` and `RealizesBounded` / `ValidProg`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct.compUnlinkIfIndexedGenProg_effect`,
  `realizesBounded_compUnlinkIfIndexedGen`, `validProg_compUnlinkIfIndexedGen`:
  `FixedCoupled` equivalence to `unlinkIfIndexedProg`, `RealizesBounded .exact`, and `ValidProg`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct.compSearchBucketGenProg_spec`,
  `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct.realizesBounded_compSearchBucketGen`,
  `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct.validProg_compSearchBucketGen`:
  exact result agreement with `searchBucketProg`, `O(1 + |L| + ovf)` `memoryCost`,
  `RealizesBounded .exact`, and `ValidProg`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct.compQueryBodyGenProg_spec`,
  `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct.realizesBounded_compQueryBodyGen`,
  `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct.validProg_compQueryBodyGen`:
  exact result agreement with `queryBodyProg`, `RealizesBounded .exact`, and `ValidProg`.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, and W. Kuszmaul, *Modern Hashing Made Simple*,
  Sections 3–4][BenderFarachColtonKuszmaulKuszmaul2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.StateTransitionSpec
  (clientState_bind clientResult_bind clientState_pure clientResult_pure)
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.SuccinctBucket
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.Succinct
open Cslib.DataStructure.HashFamily.WordRAM

attribute [local simp] Realization.memoryCost_bind'
attribute [local simp] prog_clientResult_bind StateTransitionSpec.clientState_bind
  prog_clientResult_pure
attribute [local simp] StateTransitionSpec.clientState_pure StateTransitionSpec.clientResult_map
  StateTransitionSpec.clientState_map
attribute [local simp] Realization.memoryCost_map prog_clientResult_read prog_clientState_read
attribute [local simp] prog_memoryCost_read prog_clientResult_write prog_clientState_write
attribute [local simp] prog_memoryCost_write
attribute [local irreducible] ValidProg
attribute [local valid_prog] validProg_pure validProg_bind validProg_ite

/-! ### Local Arithmetic `RealizesBounded` Helpers on `Wire` -/

private theorem rb_bindAdd1 {ε α : Type} [WordEncoding ε] [WordEncoding α]
    {x : ε → ℕ} (wx : Wire x) {q : ε × ℕ → Memory.Prog α} {safeQ : ℕ → ε × ℕ → Memory.State → Prop}
    (hQ : RealizesBounded .exact q WordEncoding.encode WordEncoding.encode safeQ (fun _ _ => 0)) :
    RealizesBounded .exact (fun e => q (e, x e + 1)) WordEncoding.encode WordEncoding.encode
      (fun w e s => Fits w (x e + 1) ∧ safeQ w (e, x e + 1) s) (fun _ _ => 0) :=
  (Wire.bindGlueBounded wx (f := (· + 1)) (g := fun _ v => v 0 + 1)
    (P := fun _ => True) (bound := fun v => v 0 + 1) (need := fun w v => Fits w (v 0 + 1))
    (fun _ i => by fin_cases i; rfl)
    (fun _ => (GlueComputable.proj 0 fun _ _ => Nat.le_succ _).add
      (GlueComputable.const 1 fun _ _ => Nat.succ_le_succ (Nat.zero_le _)) fun _ _ => le_rfl)
    (fun _ _ _ _ h => h) hQ).consequence (fun _ _ _ _ _ ⟨h1, h2⟩ => ⟨⟨trivial, h1⟩, h2⟩)
    (fun _ _ => le_rfl)

private theorem rb_bindSub1 {ε α : Type} [WordEncoding ε] [WordEncoding α]
    {x : ε → ℕ} (wx : Wire x) {q : ε × ℕ → Memory.Prog α} {safeQ : ℕ → ε × ℕ → Memory.State → Prop}
    (hQ : RealizesBounded .exact q WordEncoding.encode WordEncoding.encode safeQ (fun _ _ => 0)) :
    RealizesBounded .exact (fun e => q (e, x e - 1)) WordEncoding.encode WordEncoding.encode
      (fun w e s => 1 ≤ x e ∧ safeQ w (e, x e - 1) s) (fun _ _ => 0) :=
  (Wire.bindGlueBounded wx (f := (· - 1)) (g := fun _ v => v 0 - 1)
    (P := fun v => 1 ≤ v 0) (bound := fun v => v 0) (need := fun _ _ => True)
    (fun _ i => by fin_cases i; rfl)
    (fun _ => (GlueComputable.proj 0 fun _ _ => le_rfl).sub
      (GlueComputable.const 1 fun _ h => h) (fun _ h => h) fun _ _ => Nat.sub_le _ _)
    (fun _ _ hw _ _ => hw 0) hQ).consequence (fun _ _ _ _ _ ⟨h1, h2⟩ => ⟨⟨h1, trivial⟩, h2⟩)
    (fun _ _ => le_rfl)

private theorem rb_bindMulAdd {ε α : Type} [WordEncoding ε] [WordEncoding α]
    {a b c : ε → ℕ} (wa : Wire a) (wb : Wire b) (wc : Wire c)
    {q : ε × ℕ → Memory.Prog α} {safeQ : ℕ → ε × ℕ → Memory.State → Prop}
    (hQ : RealizesBounded .exact q WordEncoding.encode WordEncoding.encode safeQ (fun _ _ => 0)) :
    RealizesBounded .exact (fun e => q (e, a e * b e + c e)) WordEncoding.encode WordEncoding.encode
      (fun w e s => Fits w (a e * b e + c e) ∧ safeQ w (e, a e * b e + c e) s) (fun _ _ => 0) :=
  (Wire.bindGlueBounded (wa.prod (wb.prod wc)) (f := fun t : ℕ × (ℕ × ℕ) => t.1 * t.2.1 + t.2.2)
    (g := fun _ v => v 0 * v 1 + v 2) (P := fun _ => True)
    (bound := fun v => max (v 0 * v 1 + v 2) (max (v 0) (v 1)))
    (need := fun w v => Fits w (v 0 * v 1 + v 2)) (fun _ i => by fin_cases i; rfl)
    (fun _ => ((GlueComputable.proj 0 fun _ _ => (le_max_left _ _).trans (le_max_right _ _)).mul
      (GlueComputable.proj 1 fun _ _ => (le_max_right _ _).trans (le_max_right _ _))
      (fun _ _ => (Nat.le_add_right _ _).trans (le_max_left _ _))).add
      (GlueComputable.proj 2 fun _ _ => (Nat.le_add_left _ _).trans (le_max_left _ _))
      fun _ _ => le_max_left _ _)
    (fun _ _ hw _ h => max_lt h (max_lt (hw 0) (hw 1))) hQ).consequence
    (fun _ _ _ _ _ ⟨h1, h2⟩ => ⟨⟨trivial, h1⟩, h2⟩) (fun _ _ => le_rfl)

private theorem rb_bindDivMod4 {ε α : Type} [WordEncoding ε] [WordEncoding α]
    {x : ε → ℕ} (wx : Wire x) {q : ε × (ℕ × ℕ) → Memory.Prog α}
    {safeQ : ℕ → ε × (ℕ × ℕ) → Memory.State → Prop}
    (hQ : RealizesBounded .exact q WordEncoding.encode WordEncoding.encode safeQ (fun _ _ => 0)) :
    RealizesBounded .exact (fun e => q (e, (x e / 4, x e % 4)))
      WordEncoding.encode WordEncoding.encode
      (fun w e s => Fits w 4 ∧ safeQ w (e, (x e / 4, x e % 4)) s) (fun _ _ => 0) :=
  (Wire.bindGlueBounded wx (f := fun n => (n / 4, n % 4))
    (g := fun i v => if i = 0 then v 0 / 4 else v 0 % 4)
    (P := fun _ => True) (bound := fun v => max (v 0) 4) (need := fun w _ => Fits w 4)
    (fun _ i => by fin_cases i <;> rfl)
    (fun i => by
      fin_cases i
      · exact (GlueComputable.proj 0 fun _ _ => le_max_left _ _).div
          (GlueComputable.const 4 fun _ _ => le_max_right _ _) (fun _ _ => by decide)
          fun _ _ => (Nat.div_le_self _ _).trans (le_max_left _ _)
      · exact (GlueComputable.proj 0 fun _ _ => le_max_left _ _).mod
          (GlueComputable.const 4 fun _ _ => le_max_right _ _) (fun _ _ => by decide)
          fun _ _ => (Nat.mod_le _ _).trans (le_max_left _ _))
    (fun _ _ hw _ h4 => max_lt (hw 0) h4) hQ).consequence
    (fun _ _ _ _ _ ⟨h1, h2⟩ => ⟨⟨trivial, h1⟩, h2⟩) (fun _ _ => le_rfl)

private def wireCpToGmParams : Wire cpToGmParams where
  ix i :=
    (![⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨15, by decide⟩,
       ⟨16, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨23, by decide⟩,
       ⟨25, by decide⟩, ⟨26, by decide⟩, ⟨27, by decide⟩, ⟨28, by decide⟩,
       ⟨29, by decide⟩, ⟨30, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] :
      Fin 16 → Fin (WordEncoding.width CompParams)) i
  encode_eq _ i := by fin_cases i <;> rfl

private theorem CompMetaEnv.of_frontier {w cp metaBase} {s s' : Memory.State}
    (h : CompMetaEnv w cp metaBase s) (hf : s'.frontier = s.frontier) :
    CompMetaEnv w cp metaBase s' :=
  let ⟨U, V, N, hw, hN, hnU, hU, hV, hcp, hfr⟩ := h
  ⟨U, V, N, hw, hN, hnU, hU, hV, hcp, hf ▸ hfr⟩

/-! ## Section 1: Compacted `LocalMeta` Accessors and Doubly-Linked Chain Updates -/

/-- Every entry read via `compLmAt` fits in `effBucketPosBits N` bits. -/
private theorem compLmAt_lt (metaBase U w N : ℕ) (mem : ℕ → ℕ) (p : ℕ × ℕ) :
    compLmAt metaBase U w N mem p < 2 ^ effBucketPosBits N := by
  rcases p with ⟨c, idx⟩
  unfold compLmAt
  dsimp only
  split_ifs
  · exact readPacked_lt _ _ _ _ _
  · positivity

private theorem fits_of_lt_totalMicroBuckets_comp {N U w x : ℕ}
    (hN : 0 < N) (hnU : N ≤ U) (hU : U < 2 ^ w) (hx : x < totalMicroBuckets N) :
    Fits w x := by
  have hle : totalMicroBuckets N ≤ max N 1 := totalMicroBuckets_le N
  have hmax : max N 1 = N := max_eq_left hN
  exact lt_of_lt_of_le (lt_of_lt_of_le hx (hle.trans_eq hmax)) (hnU.trans hU.le) |>.trans_le le_rfl

/-- Writing `val < 2 ^ effBucketPosBits N` into `LocalMeta[c, idx]` preserves `CompOpFrame` and
couples directly to `writeLMProg` on `s_fix`. -/
private theorem fixedCoupled_writeCompLM (c : Fin 9)
    {metaBase itemBase U V w N m_cap idx val : ℕ} {s_fix s : Memory.State}
    (hw : 0 < w) (hitem : metaBase + offCompItems U w N ≤ itemBase)
    (hcpl : FixedCoupled metaBase itemBase U V w N s_fix s)
    (hidx : idx < totalMicroBuckets N) (hval : val < 2 ^ effBucketPosBits N) :
    let s' := (Memory.spec 0).clientState s
      (writeCompLMGenProg c (((mkCompParams U V w N, metaBase), idx), val))
    let s_fix' := (Memory.spec 0).clientState s_fix
      (writeLMProg U V (ghostW w) N (epochHashSpace U (ghostW w) N) c.val ((0, idx), val))
    CompOpFrame metaBase itemBase U V w N m_cap s s' ∧
    FixedCoupled metaBase itemBase U V w N s_fix' s' := by
  intro s' s_fix'
  have hwg : 0 < ghostW w := by unfold ghostW; omega
  have hs' := clientState_writeCompLMGenProg c U V w N metaBase idx val s
  obtain ⟨hlm_c, hgm_c, htd_c, hdt_c, hq_c, hv_c, hout_c⟩ :=
    writeCompLM_effect (metaBase := metaBase) (itemBase := itemBase) (U := U) (V := V)
      (m_items := epochTotalSlots N (compGmAt metaBase U w N s.mem)) c hw hitem hidx hval s.mem
  obtain ⟨_, _, hq_f, hv_f, hlm_f, hgm_f⟩ :=
    writeLMProg_effect (U := U) (V := V) (w := ghostW w) (n_max := N)
      (h_space := epochHashSpace U (ghostW w) N) (c := c.val) (base := 0) (idx := idx) (val := val)
      hwg c.isLt hidx hval s_fix
  have h1 : offCompGM U w N ≤ offTailToDense U w N := Nat.le_add_right _ _
  have h2 : offTailToDense U w N ≤ offDenseToTail U w N := Nat.le_add_right _ _
  have h3 : offDenseToTail U w N ≤ offCompItems U w N := Nat.le_add_right _ _
  dsimp only [s', s_fix']
  rw [hs']
  refine ⟨⟨rfl, fun a hm _ => hout_c a (by omega)⟩, ?_⟩
  unfold FixedCoupled
  dsimp only
  refine ⟨hgm_c.trans (hcpl.gm_eq.trans hgm_f.symm),
    hlm_c.trans (by rw [hcpl.lm_eq, hlm_f]),
    by rw [hgm_c, htd_c, hdt_c]; exact hcpl.win_inv,
    fun i => by rw [htd_c]; exact hcpl.td_lt i,
    fun i => by rw [hdt_c]; exact hcpl.dt_lt i,
    fun d hd => ?_,
    fun d hd => ?_⟩
  · rw [hgm_c] at hd ⊢
    rw [congrFun hq_c d, hdt_c, hq_f]
    exact hcpl.quot_eq d hd
  · rw [hgm_c] at hd ⊢
    rw [congrFun hv_c d, hdt_c, hv_f]
    exact hcpl.val_eq d hd

/-- Read `lmHead N (compLmAt metaBase U w N s.mem) b m` in `Memory.Prog` (`¬ReadsWidth`). -/
private def compReadLMHeadGenProg : (CompParams × ℕ) × (ℕ × ℕ) → Memory.Prog ℕ
  | ((cp, metaBase), (b, m)) => do
    let idx ← pure (b * cpNumMicro cp + m)
    readCompLMGenProg ⟨0, by decide⟩ ((cp, metaBase), idx)

private theorem clientState_compReadLMHeadGenProg
    (d : (CompParams × ℕ) × (ℕ × ℕ)) (s : Memory.State) :
    (Memory.spec 0).clientState s (compReadLMHeadGenProg d) = s := by
  rcases d with ⟨⟨cp, metaBase⟩, ⟨b, m⟩⟩
  simpa only [compReadLMHeadGenProg, pure_bind] using
    clientState_readCompLMGenProg ⟨0, by decide⟩ ((cp, metaBase), b * cpNumMicro cp + m) s

@[simp] private theorem memoryCost_compReadLMHeadGenProg
    (d : (CompParams × ℕ) × (ℕ × ℕ)) (s : Memory.State) :
    memoryCost (compReadLMHeadGenProg d) s = 2 := by
  rcases d with ⟨⟨cp, metaBase⟩, ⟨b, m⟩⟩
  dsimp only [compReadLMHeadGenProg]
  simp only [pure_bind, memoryCost_readCompLMGenProg]

private theorem clientResult_compReadLMHeadGenProg {U V w N metaBase b m : ℕ}
    (hb : b < numBuckets N) (hm : m < numMicroPerBucket N) (s : Memory.State) :
    (Memory.spec 0).clientResult s
        (compReadLMHeadGenProg ((mkCompParams U V w N, metaBase), (b, m))) =
      lmHead N (compLmAt metaBase U w N s.mem) b m := by
  dsimp only [compReadLMHeadGenProg, cpNumMicro_mk, lmHead]
  simp only [pure_bind]
  exact clientResult_readCompLMGenProg ⟨0, by decide⟩ (lmHeadIdx_lt hb hm) s

/-- Precondition for `compReadLMHeadGenProg` and `compWriteLMHeadGenProg`. -/
private def CompReadLMHeadPre (w : ℕ) : (CompParams × ℕ) × (ℕ × ℕ) → Memory.State → Prop
  | ((cp, metaBase), (b, m)), s =>
    CompMetaEnv w cp metaBase s ∧ b < numBuckets (cpN cp) ∧ m < numMicroPerBucket (cpN cp)

private theorem realizesBounded_compReadLMHeadGen :
    RealizesBounded .exact compReadLMHeadGenProg
      (WordEncoding.encode (α := (CompParams × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ))
      CompReadLMHeadPre (fun _ _ => 0) :=
  ((rb_bindMulAdd (Wire.id (ε := (CompParams × ℕ) × (ℕ × ℕ)) |>.projSnd |>.projFst)
    (Wire.id.projFst.projFst.wordAt ⟨32, by decide⟩) Wire.id.projSnd.projSnd
    (Wire.realizesBounded (Wire.id.projFst.projFst.prod Wire.id.projSnd)
      (realizesBounded_readCompLMGen ⟨0, by decide⟩))).congr
    fun _ => rfl).consequence
    (fun _ d _ _ _ h => by
      rcases d with ⟨⟨_, _⟩, ⟨_, _⟩⟩
      obtain ⟨⟨U, V, N, hw, hN, hnU, hU, hV, rfl, hfr⟩, hb, hm⟩ := h
      simp only [cpN_mk] at hb hm ⊢
      exact ⟨fits_of_lt_totalMicroBuckets_comp hN hnU hU (lmHeadIdx_lt hb hm),
        ⟨U, V, N, hw, hN, hnU, hU, hV, rfl, hfr⟩, lmHeadIdx_lt hb hm⟩) (fun _ _ => le_rfl)

private theorem validProg_compReadLMHeadGen
    {w : ℕ} {d : (CompParams × ℕ) × (ℕ × ℕ)} {s : Memory.State}
    (h : CompReadLMHeadPre w d s) : ValidProg w 0 s (compReadLMHeadGenProg d) := by
  rcases d with ⟨⟨_, _⟩, ⟨_, _⟩⟩
  rcases h with ⟨⟨U, V, N, hw, hN, hnU, hU, hV, rfl, hfr⟩, hb, hm⟩
  simp only [cpN_mk] at hb hm
  dsimp only [compReadLMHeadGenProg, cpNumMicro_mk]; simp only [pure_bind]
  exact validProg_readCompLMGen ⟨0, by decide⟩
    ⟨⟨U, V, N, hw, hN, hnU, hU, hV, rfl, hfr⟩, lmHeadIdx_lt hb hm⟩

/-- Write `val` to `lmHead N` at `(b, m)` in `Memory.Prog` (`¬ReadsWidth`). -/
private def compWriteLMHeadGenProg : ((CompParams × ℕ) × (ℕ × ℕ)) × ℕ → Memory.Prog Unit
  | (((cp, metaBase), (b, m)), val) => do
    let idx ← pure (b * cpNumMicro cp + m)
    writeCompLMGenProg ⟨0, by decide⟩ (((cp, metaBase), idx), val)

@[simp] private theorem memoryCost_compWriteLMHeadGenProg
    (d : ((CompParams × ℕ) × (ℕ × ℕ)) × ℕ) (s : Memory.State) :
    memoryCost (compWriteLMHeadGenProg d) s = 4 := by
  rcases d with ⟨⟨⟨cp, metaBase⟩, ⟨b, m⟩⟩, val⟩
  dsimp only [compWriteLMHeadGenProg]
  simp only [pure_bind, memoryCost_writeCompLMGenProg]

@[simp] private theorem frontier_compWriteLMHeadGenProg
    (d : ((CompParams × ℕ) × (ℕ × ℕ)) × ℕ) (s : Memory.State) :
    ((Memory.spec 0).clientState s (compWriteLMHeadGenProg d)).frontier = s.frontier := by
  rcases d with ⟨⟨⟨cp, metaBase⟩, ⟨b, m⟩⟩, val⟩
  dsimp only [compWriteLMHeadGenProg]
  simp only [pure_bind]
  exact frontier_writeCompLMGenProg ⟨0, by decide⟩ _ s

private theorem realizesBounded_compWriteLMHeadGen :
    RealizesBounded .exact compWriteLMHeadGenProg
      (WordEncoding.encode (α := ((CompParams × ℕ) × (ℕ × ℕ)) × ℕ))
      (WordEncoding.encode (α := Unit))
      (fun w d s => CompReadLMHeadPre w d.1 s) (fun _ _ => 0) :=
  ((rb_bindMulAdd (Wire.id (ε := ((CompParams × ℕ) × (ℕ × ℕ)) × ℕ) |>.projFst |>.projSnd |>.projFst)
    (Wire.id.projFst.projFst.projFst.wordAt ⟨32, by decide⟩) Wire.id.projFst.projSnd.projSnd
    (Wire.realizesBounded ((Wire.id.projFst.projFst.projFst.prod Wire.id.projSnd).prod
      Wire.id.projFst.projSnd)
      (realizesBounded_writeCompLMGen ⟨0, by decide⟩))).congr
    fun _ => rfl).consequence
    (fun _ d _ _ _ h => by
      rcases d with ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, _⟩
      obtain ⟨⟨U, V, N, hw, hN, hnU, hU, hV, rfl, hfr⟩, hb, hm⟩ := h
      simp only [cpN_mk] at hb hm ⊢
      exact ⟨fits_of_lt_totalMicroBuckets_comp hN hnU hU (lmHeadIdx_lt hb hm),
        ⟨U, V, N, hw, hN, hnU, hU, hV, rfl, hfr⟩, lmHeadIdx_lt hb hm⟩) (fun _ _ => le_rfl)

private theorem validProg_compWriteLMHeadGen {w : ℕ} {d : ((CompParams × ℕ) × (ℕ × ℕ)) × ℕ}
    {s : Memory.State} (h : CompReadLMHeadPre w d.1 s) :
    ValidProg w 0 s (compWriteLMHeadGenProg d) := by
  rcases d with ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, _⟩
  rcases h with ⟨⟨U, V, N, hw, hN, hnU, hU, hV, rfl, hfr⟩, hb, hm⟩
  simp only [cpN_mk] at hb hm
  dsimp only [compWriteLMHeadGenProg, cpNumMicro_mk]; simp only [pure_bind]
  exact validProg_writeCompLMGen ⟨0, by decide⟩
    ⟨⟨U, V, N, hw, hN, hnU, hU, hV, rfl, hfr⟩, lmHeadIdx_lt hb hm⟩

private theorem fixedCoupled_compWriteLMHead
    {metaBase itemBase U V w N m_cap b m val : ℕ} {s_fix s : Memory.State}
    (hw : 0 < w) (hitem : metaBase + offCompItems U w N ≤ itemBase)
    (hcpl : FixedCoupled metaBase itemBase U V w N s_fix s)
    (hb : b < numBuckets N) (hm : m < numMicroPerBucket N)
    (hval : val < 2 ^ effBucketPosBits N) :
    let s' := (Memory.spec 0).clientState s
      (compWriteLMHeadGenProg (((mkCompParams U V w N, metaBase), (b, m)), val))
    let s_fix' := (Memory.spec 0).clientState s_fix
      (writeLMHeadProg U V (ghostW w) N (epochHashSpace U (ghostW w) N) (((0, b), m), val))
    CompOpFrame metaBase itemBase U V w N m_cap s s' ∧
    FixedCoupled metaBase itemBase U V w N s_fix' s' :=
  fixedCoupled_writeCompLM ⟨0, by decide⟩ hw hitem hcpl (lmHeadIdx_lt hb hm) hval

/-- Generic 4-way `j % 4` dispatcher into `LocalMeta` sub-arrays `c_base .. c_base + 3`. -/
private def compLMMod4GenProg
    (op : Fin 9 → ((CompParams × ℕ) × ℕ) × ℕ → Memory.Prog ℕ)
    (c_base : ℕ) (hc : c_base + 3 < 9) :
    ((CompParams × ℕ) × (ℕ × ℕ)) × ℕ → Memory.Prog ℕ
  | (((cp, metaBase), (b, j)), extra) => do
    let idx ← pure (b * cpNumMicro cp + j / 4)
    let r ← pure (j % 4)
    let c0 ← pure 0
    let c1 ← pure 1
    let c2 ← pure 2
    if r = c0 then
      op ⟨c_base, by omega⟩ (((cp, metaBase), idx), extra)
    else if r = c1 then
      op ⟨c_base + 1, by omega⟩ (((cp, metaBase), idx), extra)
    else if r = c2 then
      op ⟨c_base + 2, by omega⟩ (((cp, metaBase), idx), extra)
    else
      op ⟨c_base + 3, by omega⟩ (((cp, metaBase), idx), extra)

/-- Precondition for `compLMMod4GenProg`. -/
private def CompLMMod4Pre (w : ℕ) :
    ((CompParams × ℕ) × (ℕ × ℕ)) × ℕ → Memory.State → Prop
  | (((cp, metaBase), (b, j)), _), s =>
    CompMetaEnv w cp metaBase s ∧ b < numBuckets (cpN cp) ∧ j < effBucketCap (cpN cp)

private theorem realizesBounded_compLMMod4Gen
    {op : Fin 9 → ((CompParams × ℕ) × ℕ) × ℕ → Memory.Prog ℕ}
    {c_base : ℕ} (hc : c_base + 3 < 9)
    (hop : ∀ c : Fin 9, RealizesBounded .exact (op c)
      WordEncoding.encode WordEncoding.encode
      (fun w d s => CompLMPre w d.1 s) (fun _ _ => 0)) :
    RealizesBounded .exact (compLMMod4GenProg op c_base hc)
      WordEncoding.encode WordEncoding.encode
      CompLMMod4Pre (fun _ _ => 0) := by
  let wId := Wire.id (ε := ((((((((CompParams × ℕ) × (ℕ × ℕ)) × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ) × ℕ) × ℕ))
  let wArg := (wId.projFst.projFst.projFst.projFst.projFst.projFst.projFst.prod
    wId.projFst.projFst.projFst.projSnd).prod wId.projFst.projFst.projFst.projFst.projFst.projSnd
  let wr := wId.projFst.projFst.projFst.projFst.projSnd.projSnd
  let hbr := Wire.branchEqBounded wr wId.projFst.projFst.projSnd (Wire.realizesBounded wArg (hop
    ⟨c_base, by omega⟩))
    (Wire.branchEqBounded wr wId.projFst.projSnd (Wire.realizesBounded wArg (hop ⟨c_base + 1, by
      omega⟩))
      (Wire.branchEqBounded wr wId.projSnd (Wire.realizesBounded wArg (hop ⟨c_base + 2, by omega⟩))
        (Wire.realizesBounded wArg (hop ⟨c_base + 3, by omega⟩))))
  exact ((rb_bindDivMod4 (Wire.id (ε := ((CompParams × ℕ) × (ℕ × ℕ)) × ℕ) |>.projFst |>.projSnd
    |>.projSnd)
    (rb_bindMulAdd Wire.id.projFst.projFst.projSnd.projFst
      (Wire.id.projFst.projFst.projFst.projFst.wordAt ⟨32, by decide⟩) Wire.id.projSnd.projFst
      (Wire.bindConstBounded 0 (Wire.bindConstBounded 1 (Wire.bindConstBounded 2 hbr))))).congr
    fun _ => rfl).consequence (fun w d s _ hmem h => by
      rcases d with ⟨⟨⟨cp, metaBase⟩, ⟨b, j⟩⟩, extra⟩
      obtain ⟨⟨U, V, N, hw, hN, hnU, hU, hV, rfl, hfr⟩, hb, hj⟩ := h
      have hfit_meta : Fits w (metaBase + offCompItems U w N) :=
        lt_of_le_of_lt hfr hmem.frontier_fits
      simp only [cpN_mk] at hb hj ⊢
      refine ⟨fits_const_of_offCompItems hfit_meta (by decide),
        fits_of_lt_totalMicroBuckets_comp hN hnU hU (lmSlotIdx_lt hb hj),
        fits_const_of_offCompItems hfit_meta (by decide),
        fits_const_of_offCompItems hfit_meta (by decide),
        fits_const_of_offCompItems hfit_meta (by decide), ?_⟩
      split_ifs <;> exact ⟨⟨U, V, N, hw, hN, hnU, hU, hV, rfl, hfr⟩, lmSlotIdx_lt hb hj⟩)
    (fun _ _ => le_rfl)

private theorem validProg_compLMMod4Gen
    {op : Fin 9 → ((CompParams × ℕ) × ℕ) × ℕ → Memory.Prog ℕ}
    {c_base : ℕ} (hc : c_base + 3 < 9)
    {w : ℕ} {d : ((CompParams × ℕ) × (ℕ × ℕ)) × ℕ} {s : Memory.State}
    (hop : ∀ c : Fin 9,
      CompLMPre w (d.1.1, d.1.2.1 * cpNumMicro d.1.1.1 + d.1.2.2 / 4) s →
      ValidProg w 0 s (op c ((d.1.1, d.1.2.1 * cpNumMicro d.1.1.1 + d.1.2.2 / 4), d.2)))
    (h : CompLMMod4Pre w d s) : ValidProg w 0 s (compLMMod4GenProg op c_base hc d) := by
  rcases d with ⟨⟨⟨cp, metaBase⟩, ⟨b, j⟩⟩, extra⟩
  rcases h with ⟨⟨U, V, N, hw, hN, hnU, hU, hV, rfl, hfr⟩, hb, hj⟩
  simp only [cpN_mk] at hb hj
  have hpre : CompLMPre w ((mkCompParams U V w N, metaBase),
      b * cpNumMicro (mkCompParams U V w N) + j / 4) s := by
    rw [cpNumMicro_mk]
    exact ⟨⟨U, V, N, hw, hN, hnU, hU, hV, rfl, hfr⟩, lmSlotIdx_lt hb hj⟩
  dsimp only [compLMMod4GenProg]
  simp only [pure_bind]
  valid_prog
  all_goals exact hop _ hpre

/-- Read `compLmAt (c_base + j % 4, b * numMicroPerBucket N + j / 4)` in `Memory.Prog`. -/
private def compReadLMMod4GenProg (c_base : ℕ) (hc : c_base + 3 < 9)
    (d : (CompParams × ℕ) × (ℕ × ℕ)) : Memory.Prog ℕ := do
  let z ← pure 0
  compLMMod4GenProg (fun c x => readCompLMGenProg c x.1) c_base hc (d, z)

@[simp] private theorem clientState_compReadLMMod4GenProg (c_base : ℕ) (hc : c_base + 3 < 9)
    (d : (CompParams × ℕ) × (ℕ × ℕ)) (s : Memory.State) :
    (Memory.spec 0).clientState s (compReadLMMod4GenProg c_base hc d) = s := by
  rcases d with ⟨⟨cp, metaBase⟩, ⟨b, j⟩⟩
  simp only [compReadLMMod4GenProg, compLMMod4GenProg, pure_bind]
  split_ifs <;> apply clientState_readCompLMGenProg

@[simp] private theorem memoryCost_compReadLMMod4GenProg (c_base : ℕ) (hc : c_base + 3 < 9)
    (d : (CompParams × ℕ) × (ℕ × ℕ)) (s : Memory.State) :
    memoryCost (compReadLMMod4GenProg c_base hc d) s = 2 := by
  rcases d with ⟨⟨cp, metaBase⟩, ⟨b, j⟩⟩
  dsimp only [compReadLMMod4GenProg, compLMMod4GenProg]
  simp only [pure_bind]
  split_ifs <;> simp only [memoryCost_readCompLMGenProg]

private theorem clientResult_compReadLMMod4GenProg {c_base : ℕ} (hc : c_base + 3 < 9)
    {U V w N metaBase b j : ℕ} (hb : b < numBuckets N) (hj : j < effBucketCap N)
    (s : Memory.State) :
    (Memory.spec 0).clientResult s
        (compReadLMMod4GenProg c_base hc ((mkCompParams U V w N, metaBase), (b, j))) =
      compLmAt metaBase U w N s.mem (c_base + j % 4, b * numMicroPerBucket N + j / 4) := by
  have hidx := lmSlotIdx_lt hb hj
  have hmod : j % 4 < 4 := Nat.mod_lt j (by decide)
  dsimp only [compReadLMMod4GenProg, compLMMod4GenProg, cpNumMicro_mk]
  simp only [pure_bind]
  split_ifs with h0 h1 h2
  · rw [h0, Nat.add_zero]
    exact clientResult_readCompLMGenProg ⟨c_base, by omega⟩ hidx s
  · rw [h1]
    exact clientResult_readCompLMGenProg ⟨c_base + 1, by omega⟩ hidx s
  · rw [h2]
    exact clientResult_readCompLMGenProg ⟨c_base + 2, by omega⟩ hidx s
  · have h3 : j % 4 = 3 := by omega
    rw [h3]
    exact clientResult_readCompLMGenProg ⟨c_base + 3, by omega⟩ hidx s

private theorem realizesBounded_compReadLMMod4Gen {c_base : ℕ} (hc : c_base + 3 < 9) :
    RealizesBounded .exact (compReadLMMod4GenProg c_base hc)
      (WordEncoding.encode (α := (CompParams × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ))
      (fun w d s => CompLMMod4Pre w (d, 0) s) (fun _ _ => 0) :=
  ((Wire.bindConstBounded 0 (realizesBounded_compLMMod4Gen hc fun c =>
    Wire.realizesBounded Wire.id.projFst (realizesBounded_readCompLMGen c))).congr fun _ =>
      rfl).consequence
    (fun w _ _ _ _ h => ⟨Nat.two_pow_pos w, h⟩) (fun _ _ => le_rfl)

private theorem validProg_compReadLMMod4Gen {c_base : ℕ} (hc : c_base + 3 < 9) {w : ℕ}
    {d : (CompParams × ℕ) × (ℕ × ℕ)} {s : Memory.State} (h : CompLMMod4Pre w (d, 0) s) :
    ValidProg w 0 s (compReadLMMod4GenProg c_base hc d) := by
  dsimp only [compReadLMMod4GenProg]
  simp only [pure_bind]
  exact validProg_compLMMod4Gen hc (d := (d, 0)) (fun c hpre => validProg_readCompLMGen c hpre) h

/-- Write `val` to `compLmAt (c_base + j % 4, b * numMicroPerBucket N + j / 4)`. -/
private def compWriteLMMod4GenProg (c_base : ℕ) (hc : c_base + 3 < 9)
    (d : ((CompParams × ℕ) × (ℕ × ℕ)) × ℕ) : Memory.Prog Unit := do
  let _ ← compLMMod4GenProg
    (fun c x => do
      writeCompLMGenProg c x
      pure 0)
    c_base hc d
  pure ()

@[simp] private theorem memoryCost_compWriteLMMod4GenProg (c_base : ℕ) (hc : c_base + 3 < 9)
    (d : ((CompParams × ℕ) × (ℕ × ℕ)) × ℕ) (s : Memory.State) :
    memoryCost (compWriteLMMod4GenProg c_base hc d) s = 4 := by
  rcases d with ⟨⟨⟨cp, metaBase⟩, ⟨b, j⟩⟩, val⟩
  prog_cost [compWriteLMMod4GenProg, compLMMod4GenProg, memoryCost_writeCompLMGenProg]

@[simp] private theorem frontier_compWriteLMMod4GenProg (c_base : ℕ) (hc : c_base + 3 < 9)
    (d : ((CompParams × ℕ) × (ℕ × ℕ)) × ℕ) (s : Memory.State) :
    ((Memory.spec 0).clientState s (compWriteLMMod4GenProg c_base hc d)).frontier = s.frontier := by
  rcases d with ⟨⟨⟨cp, metaBase⟩, ⟨b, j⟩⟩, val⟩
  dsimp only [compWriteLMMod4GenProg, compLMMod4GenProg]
  simp only [pure_bind]
  split_ifs
  all_goals
    rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_bind,
      StateTransitionSpec.clientState_pure, StateTransitionSpec.clientState_pure]
    exact frontier_writeCompLMGenProg _ _ s

private theorem realizesBounded_compWriteLMMod4Gen {c_base : ℕ} (hc : c_base + 3 < 9) :
    RealizesBounded .exact (compWriteLMMod4GenProg c_base hc)
      (WordEncoding.encode (α := ((CompParams × ℕ) × (ℕ × ℕ)) × ℕ))
      (WordEncoding.encode (α := Unit)) CompLMMod4Pre (fun _ _ => 0) :=
  (((realizesBounded_compLMMod4Gen hc fun c =>
    ((realizesBounded_writeCompLMGen c).bind₀ (Wire.bindConstBounded 0 (Wire.pureBounded
      Wire.id.projSnd))).consequence
      (fun w _ _ _ _ h => ⟨h, Nat.two_pow_pos w, trivial⟩) (fun _ _ => le_rfl)).bind₀
    Wire.pureUnitBounded).congr fun _ => rfl).consequence (fun _ _ _ _ _ h => ⟨h, trivial⟩)
    (fun _ _ => le_rfl)

private theorem validProg_compWriteLMMod4Gen {c_base : ℕ} (hc : c_base + 3 < 9) {w : ℕ}
    {d : ((CompParams × ℕ) × (ℕ × ℕ)) × ℕ} {s : Memory.State} (h : CompLMMod4Pre w d s) :
    ValidProg w 0 s (compWriteLMMod4GenProg c_base hc d) := by
  dsimp only [compWriteLMMod4GenProg]
  valid_prog
  refine validProg_compLMMod4Gen hc (fun c hpre => ?_) h
  valid_prog
  exact validProg_writeCompLMGen c hpre

private theorem fixedCoupled_compWriteLMMod4 {c_base : ℕ} (hc : c_base + 3 < 9)
    {metaBase itemBase U V w N m_cap b j val : ℕ} {s_fix s : Memory.State}
    (hw : 0 < w) (hitem : metaBase + offCompItems U w N ≤ itemBase)
    (hcpl : FixedCoupled metaBase itemBase U V w N s_fix s)
    (hb : b < numBuckets N) (hj : j < effBucketCap N)
    (hval : val < 2 ^ effBucketPosBits N) :
    let s' := (Memory.spec 0).clientState s
      (compWriteLMMod4GenProg c_base hc (((mkCompParams U V w N, metaBase), (b, j)), val))
    let s_fix' := (Memory.spec 0).clientState s_fix
      (writeLMMod4Prog U V (ghostW w) N (epochHashSpace U (ghostW w) N)
        c_base hc (((0, b), j), val))
    CompOpFrame metaBase itemBase U V w N m_cap s s' ∧
    FixedCoupled metaBase itemBase U V w N s_fix' s' := by
  have hidx := lmSlotIdx_lt hb hj
  change CompOpFrame _ _ _ _ _ _ _ _ _ ∧ FixedCoupled _ _ _ _ _ _ _ _
  dsimp only [compWriteLMMod4GenProg, compLMMod4GenProg, writeLMMod4Prog, writeLMMod4GenProg,
    lmWriteBase, lmWriteBucket, lmWriteIdx, lmWriteVal, cpNumMicro_mk]
  simp only [p_numMicro_mk, writeLMGenProg_mk, pure_bind]
  split_ifs
  all_goals
    rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_bind,
      StateTransitionSpec.clientState_pure, StateTransitionSpec.clientState_pure]
  · exact fixedCoupled_writeCompLM ⟨c_base, by omega⟩ hw hitem hcpl hidx hval
  · exact fixedCoupled_writeCompLM ⟨c_base + 1, by omega⟩ hw hitem hcpl hidx hval
  · exact fixedCoupled_writeCompLM ⟨c_base + 2, by omega⟩ hw hitem hcpl hidx hval
  · exact fixedCoupled_writeCompLM ⟨c_base + 3, by omega⟩ hw hitem hcpl hidx hval

/-- Prepend local slot `j_new` to micro-bucket chain `(b, m)` in compacted `LocalMeta`
(`¬ReadsWidth`). -/
private def compLmPrependGenProg : ((CompParams × ℕ) × (ℕ × ℕ)) × ℕ → Memory.Prog Unit
  | (((cp, metaBase), (b, m)), j_new) => do
    let old_h ← compReadLMHeadGenProg ((cp, metaBase), (b, m))
    let ptr_new ← pure (j_new + 1)
    let z ← pure 0
    compWriteLMMod4GenProg 1 (by decide) (((cp, metaBase), (b, j_new)), z)
    compWriteLMMod4GenProg 5 (by decide) (((cp, metaBase), (b, j_new)), old_h)
    if z < old_h then do
      let old_idx ← pure (old_h - 1)
      compWriteLMMod4GenProg 1 (by decide) (((cp, metaBase), (b, old_idx)), ptr_new)
      compWriteLMHeadGenProg (((cp, metaBase), (b, m)), ptr_new)
    else
      compWriteLMHeadGenProg (((cp, metaBase), (b, m)), ptr_new)

private theorem memoryCost_compLmPrependGenProg_le
    (d : ((CompParams × ℕ) × (ℕ × ℕ)) × ℕ) (s : Memory.State) :
    memoryCost (compLmPrependGenProg d) s ≤ 18 := by
  rcases d with ⟨⟨⟨cp, metaBase⟩, ⟨b, m⟩⟩, j_new⟩
  prog_cost [compLmPrependGenProg, memoryCost_compReadLMHeadGenProg,
    memoryCost_compWriteLMMod4GenProg, memoryCost_compWriteLMHeadGenProg]

/-- Precondition for `compLmPrependGenProg`. -/
private def CompLmPrependPre (w : ℕ) :
    ((CompParams × ℕ) × (ℕ × ℕ)) × ℕ → Memory.State → Prop
  | (((cp, metaBase), (b, m)), j_new), s =>
    ∃ U V N,
      0 < w ∧ 0 < N ∧ N ≤ U ∧ U < 2 ^ w ∧ V ≤ 2 ^ w ∧
      cp = mkCompParams U V w N ∧
      metaBase + offCompItems U w N ≤ s.frontier ∧
      b < numBuckets N ∧ m < numMicroPerBucket N ∧ j_new < effBucketCap N ∧ j_new < N ∧
      lmHead N (compLmAt metaBase U w N s.mem) b m ≤ effBucketCap N

private theorem compLmPrependGenProg_effect {metaBase itemBase U V w N m_cap b m j_new : ℕ}
    {s_fix s : Memory.State}
    (hw : 0 < w) (hitem : metaBase + offCompItems U w N ≤ itemBase)
    (hcpl : FixedCoupled metaBase itemBase U V w N s_fix s)
    (hb : b < numBuckets N) (hm : m < numMicroPerBucket N)
    (hj_cap : j_new < effBucketCap N) (hj_N : j_new < N)
    (hold : lmHead N (compLmAt metaBase U w N s.mem) b m ≤ effBucketCap N) :
    let s' := (Memory.spec 0).clientState s
      (compLmPrependGenProg (((mkCompParams U V w N, metaBase), (b, m)), j_new))
    let s_fix' := (Memory.spec 0).clientState s_fix
      (lmPrependProg U V (ghostW w) N (epochHashSpace U (ghostW w) N) (((0, b), m), j_new))
    CompOpFrame metaBase itemBase U V w N m_cap s s' ∧
    FixedCoupled metaBase itemBase U V w N s_fix' s' := by
  intro s' s_fix'
  set old_h := lmHead N (compLmAt metaBase U w N s.mem) b m
  have hold_fix : lmHead N (lmAt 0 U V (ghostW w) N (epochHashSpace U (ghostW w) N) s_fix.mem) b m =
      old_h := by
    dsimp only [old_h]
    rw [hcpl.lm_eq]
  have hval_lt : j_new + 1 < 2 ^ effBucketPosBits N :=
    (Nat.succ_le_of_lt (lt_min hj_N hj_cap)).trans_lt
      (min_effBucketCap_lt_two_pow_effBucketPosBits N)
  have h0_lt : 0 < 2 ^ effBucketPosBits N := Nat.two_pow_pos _
  have hold_lt : old_h < 2 ^ effBucketPosBits N := compLmAt_lt metaBase U w N s.mem _
  obtain ⟨hf1, hc1⟩ := fixedCoupled_compWriteLMMod4 (c_base := 1) (by decide)
    (m_cap := m_cap) hw hitem hcpl hb hj_cap h0_lt
  set s₁ := (Memory.spec 0).clientState s
    (compWriteLMMod4GenProg 1 (by decide) (((mkCompParams U V w N, metaBase), (b, j_new)), 0))
  set sf₁ := (Memory.spec 0).clientState s_fix
    (writeLMPrevProg U V (ghostW w) N (epochHashSpace U (ghostW w) N) (((0, b), j_new), 0))
  obtain ⟨hf2, hc2⟩ := fixedCoupled_compWriteLMMod4 (c_base := 5) (by decide)
    (m_cap := m_cap) hw hitem hc1 hb hj_cap hold_lt
  set s₂ := (Memory.spec 0).clientState s₁
    (compWriteLMMod4GenProg 5 (by decide) (((mkCompParams U V w N, metaBase), (b, j_new)), old_h))
  set sf₂ := (Memory.spec 0).clientState sf₁
    (writeLMNextProg U V (ghostW w) N (epochHashSpace U (ghostW w) N) (((0, b), j_new), old_h))
  have hs'_eq : s' = (Memory.spec 0).clientState s₂
      (if 0 < old_h then do
        compWriteLMMod4GenProg 1 (by decide)
          (((mkCompParams U V w N, metaBase), (b, old_h - 1)), j_new + 1)
        compWriteLMHeadGenProg (((mkCompParams U V w N, metaBase), (b, m)), j_new + 1)
      else compWriteLMHeadGenProg (((mkCompParams U V w N, metaBase), (b, m)), j_new + 1)) := by
    dsimp only [s', s₂, s₁, compLmPrependGenProg]
    simp only [pure_bind]
    rw [clientState_bind, clientState_compReadLMHeadGenProg,
      clientResult_compReadLMHeadGenProg hb hm s, clientState_bind, clientState_bind]
  have hs_fix'_eq : s_fix' = (Memory.spec 0).clientState sf₂
      (if 0 < old_h then do
        writeLMPrevProg U V (ghostW w) N (epochHashSpace U (ghostW w) N)
          (((0, b), old_h - 1), j_new + 1)
        writeLMHeadProg U V (ghostW w) N (epochHashSpace U (ghostW w) N) (((0, b), m), j_new + 1)
      else writeLMHeadProg U V (ghostW w) N (epochHashSpace U (ghostW w) N)
        (((0, b), m), j_new + 1)) := by
    dsimp only [s_fix', sf₂, sf₁]
    unfold lmPrependProg lmPrependGenProg
    simp only [readLMHeadGenProg_mk, writeLMPrevGenProg_mk, writeLMNextGenProg_mk,
      writeLMHeadGenProg_mk, pure_bind]
    rw [clientState_bind, clientState_readLMHeadProg,
      clientResult_readLMHeadProg s_fix hb hm, hold_fix, clientState_bind, clientState_bind]
  rw [hs'_eq, hs_fix'_eq]
  split_ifs with hpos
  · have hold_idx : old_h - 1 < effBucketCap N := by omega
    rw [clientState_bind, clientState_bind]
    obtain ⟨hf3, hc3⟩ := fixedCoupled_compWriteLMMod4 (c_base := 1) (by decide)
      (m_cap := m_cap) hw hitem hc2 hb hold_idx hval_lt
    set s₃ := (Memory.spec 0).clientState s₂
      (compWriteLMMod4GenProg 1 (by decide)
        (((mkCompParams U V w N, metaBase), (b, old_h - 1)), j_new + 1))
    set sf₃ := (Memory.spec 0).clientState sf₂
      (writeLMPrevProg U V (ghostW w) N (epochHashSpace U (ghostW w) N)
        (((0, b), old_h - 1), j_new + 1))
    obtain ⟨hf4, hc4⟩ := fixedCoupled_compWriteLMHead
      (m_cap := m_cap) (s_fix := sf₃) (s := s₃) hw hitem hc3 hb hm hval_lt
    exact ⟨hf1.trans (hf2.trans (hf3.trans hf4)), hc4⟩
  · obtain ⟨hf4, hc4⟩ := fixedCoupled_compWriteLMHead (m_cap := m_cap) hw hitem hc2 hb hm hval_lt
    exact ⟨hf1.trans (hf2.trans hf4), hc4⟩

private theorem realizesBounded_compLmPrependGen :
    RealizesBounded .exact compLmPrependGenProg
      (WordEncoding.encode (α := ((CompParams × ℕ) × (ℕ × ℕ)) × ℕ))
      (WordEncoding.encode (α := Unit)) CompLmPrependPre (fun _ _ => 0) :=
  (((Wire.realizesBounded Wire.id.projFst realizesBounded_compReadLMHeadGen).bind₀
    (rb_bindAdd1 Wire.id.projFst.projSnd
      (Wire.bindConstBounded 0
        ((Wire.realizesBounded ((Wire.id.projFst.projFst.projFst.projFst.projFst.prod
          (Wire.id.projFst.projFst.projFst.projFst.projSnd.projFst.prod
          Wire.id.projFst.projFst.projFst.projSnd)).prod Wire.id.projSnd)
          (realizesBounded_compWriteLMMod4Gen (c_base := 1) (by decide))).bind₀
          ((Wire.realizesBounded ((Wire.id.projFst.projFst.projFst.projFst.projFst.projFst.prod
            (Wire.id.projFst.projFst.projFst.projFst.projFst.projSnd.projFst.prod
            Wire.id.projFst.projFst.projFst.projFst.projSnd)).prod
              Wire.id.projFst.projFst.projFst.projSnd)
            (realizesBounded_compWriteLMMod4Gen (c_base := 5) (by decide))).bind₀
            (Wire.branchLtBounded Wire.id.projFst.projFst.projSnd
              Wire.id.projFst.projFst.projFst.projFst.projSnd
              (rb_bindSub1 Wire.id.projFst.projFst.projFst.projFst.projSnd
                ((Wire.realizesBounded
                  ((Wire.id.projFst.projFst.projFst.projFst.projFst.projFst.projFst.projFst.prod
                  ((Wire.id.projFst.projFst.projFst.projFst.projFst.projFst.projFst.projSnd
                    |>.projFst).prod Wire.id.projSnd)).prod
                    Wire.id.projFst.projFst.projFst.projFst.projSnd)
                  (realizesBounded_compWriteLMMod4Gen (c_base := 1) (by decide))).bind₀
                  (Wire.realizesBounded
                    (Wire.id.projFst.projFst.projFst.projFst.projFst.projFst.projFst.projFst.prod
                    Wire.id.projFst.projFst.projFst.projFst.projFst.projSnd)
                    realizesBounded_compWriteLMHeadGen)))
              (Wire.realizesBounded (Wire.id.projFst.projFst.projFst.projFst.projFst.projFst.prod
                Wire.id.projFst.projFst.projFst.projSnd)
                realizesBounded_compWriteLMHeadGen))))))).congr
    fun _ => rfl).consequence (fun w ⟨⟨⟨_, metaBase⟩, ⟨b, m⟩⟩, j_new⟩ s _ _ h => by
      obtain ⟨U, V, N, hw, hN, hnU, hU, hV, rfl, hfr, hb, hm, hj_cap, hj_N, hold⟩ := h
      have henv : CompMetaEnv w (mkCompParams U V w N) metaBase s :=
        ⟨U, V, N, hw, hN, hnU, hU, hV, rfl, hfr⟩
      have hfm : ∀ c hc d s', ((Memory.spec 0).clientState s'
          (compWriteLMMod4GenProg c hc d)).frontier = s'.frontier :=
        fun c hc d s' => frontier_compWriteLMMod4GenProg c hc d s'
      refine ⟨⟨henv, by simpa only [cpN_mk] using And.intro hb hm⟩,
        lt_of_le_of_lt ((Nat.succ_le_of_lt hj_N).trans hnU) hU, Nat.two_pow_pos w,
        ⟨henv.of_frontier (by rw [clientState_compReadLMHeadGenProg]),
          by simpa only [cpN_mk] using And.intro hb hj_cap⟩,
        ⟨henv.of_frontier (by rw [hfm, clientState_compReadLMHeadGenProg]),
          by simpa only [cpN_mk] using And.intro hb hj_cap⟩, ?_⟩
      dsimp only
      rw [clientResult_compReadLMHeadGenProg hb hm s]
      split_ifs with hpos
      · exact ⟨hpos,
          ⟨henv.of_frontier (by rw [hfm, hfm, clientState_compReadLMHeadGenProg]),
            by simpa only [cpN_mk] using And.intro hb (by omega : lmHead N _ b m - 1 < _)⟩,
          henv.of_frontier (by rw [hfm, hfm, hfm, clientState_compReadLMHeadGenProg]),
          by simpa only [cpN_mk] using And.intro hb hm⟩
      · exact ⟨henv.of_frontier (by rw [hfm, hfm, clientState_compReadLMHeadGenProg]),
          by simpa only [cpN_mk] using And.intro hb hm⟩) (fun _ _ => le_rfl)

private theorem validProg_compLmPrependGen {w : ℕ} {d : ((CompParams × ℕ) × (ℕ × ℕ)) × ℕ}
    {s : Memory.State} (h : CompLmPrependPre w d s) :
    ValidProg w 0 s (compLmPrependGenProg d) := by
  rcases d with ⟨⟨⟨_, metaBase⟩, ⟨b, m⟩⟩, j_new⟩
  obtain ⟨U, V, N, hw, hN, hnU, hU, hV, rfl, hfr, hb, hm, hj_cap, _, hold⟩ := h
  have henv : CompMetaEnv w (mkCompParams U V w N) metaBase s :=
    ⟨U, V, N, hw, hN, hnU, hU, hV, rfl, hfr⟩
  dsimp only [compLmPrependGenProg]
  simp only [pure_bind]
  valid_prog with [clientState_compReadLMHeadGenProg, clientResult_compReadLMHeadGenProg hb hm s]
  · exact validProg_compReadLMHeadGen ⟨henv, hb, hm⟩
  · exact validProg_compWriteLMMod4Gen (by decide) ⟨henv, hb, hj_cap⟩
  · exact validProg_compWriteLMMod4Gen (by decide)
      ⟨henv.of_frontier (frontier_compWriteLMMod4GenProg 1 (by decide) _ s), hb, hj_cap⟩
  · rename_i hpos
    refine validProg_compWriteLMMod4Gen (by decide)
      ⟨henv.of_frontier ((frontier_compWriteLMMod4GenProg 5 (by decide) _ _).trans
        (frontier_compWriteLMMod4GenProg 1 (by decide) _ s)), hb, by simp only [cpN_mk]; omega⟩
  · exact validProg_compWriteLMHeadGen ⟨henv.of_frontier (by
      simp only [frontier_compWriteLMMod4GenProg]),
      hb, hm⟩
  · exact validProg_compWriteLMHeadGen ⟨henv.of_frontier (by
      simp only [frontier_compWriteLMMod4GenProg]),
      hb, hm⟩

/-- Unlink local slot `j_del` from micro-bucket chain `(b, m)` in compacted `LocalMeta`
(`¬ReadsWidth`). -/
private def compLmUnlinkGenProg : ((CompParams × ℕ) × (ℕ × ℕ)) × ℕ → Memory.Prog Unit
  | (((cp, metaBase), (b, m)), j_del) => do
    let p ← compReadLMMod4GenProg 1 (by decide) ((cp, metaBase), (b, j_del))
    let n ← compReadLMMod4GenProg 5 (by decide) ((cp, metaBase), (b, j_del))
    let z ← pure 0
    let _ ← (if z < p then
        compWriteLMMod4GenProg 5 (by decide) (((cp, metaBase), (b, p - 1)), n)
      else
        compWriteLMHeadGenProg (((cp, metaBase), (b, m)), n))
    if z < n then
      compWriteLMMod4GenProg 1 (by decide) (((cp, metaBase), (b, n - 1)), p)
    else
      pure ()

private theorem memoryCost_compLmUnlinkGenProg_le
    (d : ((CompParams × ℕ) × (ℕ × ℕ)) × ℕ) (s : Memory.State) :
    memoryCost (compLmUnlinkGenProg d) s ≤ 12 := by
  rcases d with ⟨⟨⟨cp, metaBase⟩, ⟨b, m⟩⟩, j_del⟩
  prog_cost [compLmUnlinkGenProg, memoryCost_compReadLMMod4GenProg,
    memoryCost_compWriteLMMod4GenProg, memoryCost_compWriteLMHeadGenProg]

/-- Precondition for `compLmUnlinkGenProg`. -/
private def CompLmUnlinkPre (w : ℕ) :
    ((CompParams × ℕ) × (ℕ × ℕ)) × ℕ → Memory.State → Prop
  | (((cp, metaBase), (b, m)), j_del), s =>
    ∃ U V N,
      0 < w ∧ 0 < N ∧ N ≤ U ∧ U < 2 ^ w ∧ V ≤ 2 ^ w ∧
      cp = mkCompParams U V w N ∧
      metaBase + offCompItems U w N ≤ s.frontier ∧
      b < numBuckets N ∧ m < numMicroPerBucket N ∧ j_del < effBucketCap N ∧
      lmPrev N (compLmAt metaBase U w N s.mem) b j_del ≤ effBucketCap N ∧
      lmNext N (compLmAt metaBase U w N s.mem) b j_del ≤ effBucketCap N

private theorem compLmUnlinkGenProg_effect {metaBase itemBase U V w N m_cap b m j_del : ℕ}
    {s_fix s : Memory.State}
    (hw : 0 < w) (hitem : metaBase + offCompItems U w N ≤ itemBase)
    (hcpl : FixedCoupled metaBase itemBase U V w N s_fix s)
    (hb : b < numBuckets N) (hm : m < numMicroPerBucket N)
    (hj_cap : j_del < effBucketCap N)
    (hp_le : lmPrev N (compLmAt metaBase U w N s.mem) b j_del ≤ effBucketCap N)
    (hn_le : lmNext N (compLmAt metaBase U w N s.mem) b j_del ≤ effBucketCap N) :
    let s' := (Memory.spec 0).clientState s
      (compLmUnlinkGenProg (((mkCompParams U V w N, metaBase), (b, m)), j_del))
    let s_fix' := (Memory.spec 0).clientState s_fix
      (lmUnlinkProg U V (ghostW w) N (epochHashSpace U (ghostW w) N) (((0, b), m), j_del))
    CompOpFrame metaBase itemBase U V w N m_cap s s' ∧
    FixedCoupled metaBase itemBase U V w N s_fix' s' := by
  intro s' s_fix'
  set p := lmPrev N (compLmAt metaBase U w N s.mem) b j_del
  set n := lmNext N (compLmAt metaBase U w N s.mem) b j_del
  have hp_fix : lmPrev N (lmAt 0 U V (ghostW w) N (epochHashSpace U (ghostW w) N) s_fix.mem) b j_del
      = p := by dsimp only [p]; rw [hcpl.lm_eq]
  have hn_fix : lmNext N (lmAt 0 U V (ghostW w) N (epochHashSpace U (ghostW w) N) s_fix.mem) b j_del
      = n := by dsimp only [n]; rw [hcpl.lm_eq]
  set s₁ := (Memory.spec 0).clientState s
    (if 0 < p then compWriteLMMod4GenProg 5 (by decide)
        (((mkCompParams U V w N, metaBase), (b, p - 1)), n)
      else compWriteLMHeadGenProg (((mkCompParams U V w N, metaBase), (b, m)), n))
  set sf₁ := if 0 < p then
      (Memory.spec 0).clientState s_fix
        (writeLMNextProg U V (ghostW w) N (epochHashSpace U (ghostW w) N) (((0, b), p - 1), n))
    else
      (Memory.spec 0).clientState s_fix
        (writeLMHeadProg U V (ghostW w) N (epochHashSpace U (ghostW w) N) (((0, b), m), n))
  have hs'_eq : s' = (Memory.spec 0).clientState s₁
      (if 0 < n then compWriteLMMod4GenProg 1 (by decide)
          (((mkCompParams U V w N, metaBase), (b, n - 1)), p)
        else pure ()) := by
    dsimp only [s', s₁, p, n, compLmUnlinkGenProg]
    simp only [pure_bind]
    rw [clientState_bind, clientState_compReadLMMod4GenProg,
      clientResult_compReadLMMod4GenProg (by decide) hb hj_cap s,
      clientState_bind, clientState_compReadLMMod4GenProg,
      clientResult_compReadLMMod4GenProg (by decide) hb hj_cap s, clientState_bind]
    rfl
  have hs_fix'_eq : s_fix' = if 0 < n then
      (Memory.spec 0).clientState sf₁
        (writeLMPrevProg U V (ghostW w) N (epochHashSpace U (ghostW w) N) (((0, b), n - 1), p))
    else sf₁ := by
    dsimp only [s_fix', sf₁]; unfold lmUnlinkProg lmUnlinkGenProg
    simp only [readLMPrevGenProg_mk, readLMNextGenProg_mk, writeLMNextGenProg_mk,
      writeLMHeadGenProg_mk, writeLMPrevGenProg_mk, pure_bind]
    rw [clientState_bind, clientState_readLMPrevProg,
      clientResult_readLMPrevProg s_fix hb hj_cap, hp_fix,
      clientState_bind, clientState_readLMNextProg,
      clientResult_readLMNextProg s_fix hb hj_cap, hn_fix]
    split_ifs <;> rw [clientState_bind] <;> rfl
  have hp_lt : p < 2 ^ effBucketPosBits N := compLmAt_lt metaBase U w N s.mem _
  have hn_lt : n < 2 ^ effBucketPosBits N := compLmAt_lt metaBase U w N s.mem _
  obtain ⟨hf1, hc1⟩ : CompOpFrame metaBase itemBase U V w N m_cap s s₁ ∧
      FixedCoupled metaBase itemBase U V w N sf₁ s₁ := by
    dsimp only [s₁, sf₁]
    split_ifs with hp_pos
    · have hp_idx : p - 1 < effBucketCap N := by omega
      exact fixedCoupled_compWriteLMMod4 (c_base := 5) (by decide) hw hitem hcpl hb hp_idx hn_lt
    · exact fixedCoupled_compWriteLMHead hw hitem hcpl hb hm hn_lt
  rw [hs'_eq, hs_fix'_eq]
  split_ifs with hn_pos
  · have hn_idx : n - 1 < effBucketCap N := by omega
    obtain ⟨hf2, hc2⟩ := fixedCoupled_compWriteLMMod4 (c_base := 1) (by decide)
      (m_cap := m_cap) hw hitem hc1 hb hn_idx hp_lt
    exact ⟨hf1.trans hf2, hc2⟩
  · exact ⟨hf1, hc1⟩

private theorem realizesBounded_compLmUnlinkGen :
    RealizesBounded .exact compLmUnlinkGenProg
      (WordEncoding.encode (α := ((CompParams × ℕ) × (ℕ × ℕ)) × ℕ))
      (WordEncoding.encode (α := Unit)) CompLmUnlinkPre (fun _ _ => 0) :=
  (((Wire.realizesBounded (Wire.id.projFst.projFst.prod (Wire.id.projFst.projSnd.projFst.prod
    Wire.id.projSnd))
    (realizesBounded_compReadLMMod4Gen (c_base := 1) (by decide))).bind₀
    ((Wire.realizesBounded (Wire.id.projFst.projFst.projFst.prod
      (Wire.id.projFst.projFst.projSnd.projFst.prod Wire.id.projFst.projSnd))
      (realizesBounded_compReadLMMod4Gen (c_base := 5) (by decide))).bind₀
      (Wire.bindConstBounded 0
        ((Wire.branchLtBounded Wire.id.projSnd Wire.id.projFst.projFst.projSnd
          (rb_bindSub1 Wire.id.projFst.projFst.projSnd
            (Wire.realizesBounded ((Wire.id.projFst.projFst.projFst.projFst.projFst.projFst.prod
              (Wire.id.projFst.projFst.projFst.projFst.projFst.projSnd.projFst.prod
              Wire.id.projSnd)).prod Wire.id.projFst.projFst.projSnd)
              (realizesBounded_compWriteLMMod4Gen (c_base := 5) (by decide))))
          (Wire.realizesBounded (Wire.id.projFst.projFst.projFst.projFst.prod
            Wire.id.projFst.projSnd)
            realizesBounded_compWriteLMHeadGen)).bind₀
          (Wire.branchLtBounded Wire.id.projFst.projSnd Wire.id.projFst.projFst.projSnd
            (rb_bindSub1 Wire.id.projFst.projFst.projSnd
              (Wire.realizesBounded
                ((Wire.id.projFst.projFst.projFst.projFst.projFst.projFst.projFst.prod
                (Wire.id.projFst.projFst.projFst.projFst.projFst.projFst.projSnd.projFst.prod
                Wire.id.projSnd)).prod
                  Wire.id.projFst.projFst.projFst.projFst.projSnd)
                (realizesBounded_compWriteLMMod4Gen (c_base := 1) (by decide))))
            Wire.pureUnitBounded))))).congr fun _ => rfl).consequence
    (fun w ⟨⟨⟨_, metaBase⟩, ⟨b, m⟩⟩, j_del⟩ s _ _ h => by
      obtain ⟨U, V, N, hw, hN, hnU, hU, hV, rfl, hfr, hb, hm, hj_cap, hp_le, hn_le⟩ := h
      dsimp only [lmPrev, lmNext] at hp_le hn_le
      have henv : CompMetaEnv w (mkCompParams U V w N) metaBase s :=
        ⟨U, V, N, hw, hN, hnU, hU, hV, rfl, hfr⟩
      have hst : ∀ c hc d s', (Memory.spec 0).clientState s' (compReadLMMod4GenProg c hc d) = s' :=
        clientState_compReadLMMod4GenProg
      refine ⟨⟨henv, hb, hj_cap⟩, ?_, Nat.two_pow_pos w, ?_, ?_⟩
      · rw [hst]
        exact ⟨henv, hb, hj_cap⟩
      · dsimp only
        rw [hst, clientResult_compReadLMMod4GenProg (by decide) hb hj_cap s, hst]
        split_ifs with hpos
        · exact ⟨hpos, henv, by simpa only [cpN_mk] using And.intro hb (by omega : _ < _)⟩
        · exact ⟨henv, by simpa only [cpN_mk] using And.intro hb hm⟩
      · dsimp only
        rw [hst, clientResult_compReadLMMod4GenProg (by decide) hb hj_cap s, hst]
        split_ifs with hpos
        · exact ⟨hpos, henv.of_frontier (frontier_compWriteLMMod4GenProg 5 (by decide) _ s),
            by simpa only [cpN_mk] using And.intro hb (by omega : _ < _)⟩
        · exact ⟨hpos, henv.of_frontier (frontier_compWriteLMHeadGenProg _ s),
            by simpa only [cpN_mk] using And.intro hb (by omega : _ < _)⟩) (fun _ _ => le_rfl)

private theorem validProg_compLmUnlinkGen {w : ℕ} {d : ((CompParams × ℕ) × (ℕ × ℕ)) × ℕ}
    {s : Memory.State} (h : CompLmUnlinkPre w d s) :
    ValidProg w 0 s (compLmUnlinkGenProg d) := by
  rcases d with ⟨⟨⟨_, metaBase⟩, ⟨b, m⟩⟩, j_del⟩
  obtain ⟨U, V, N, hw, hN, hnU, hU, hV, rfl, hfr, hb, hm, hj_cap, hp_le, hn_le⟩ := h
  have henv : CompMetaEnv w (mkCompParams U V w N) metaBase s :=
    ⟨U, V, N, hw, hN, hnU, hU, hV, rfl, hfr⟩
  dsimp only [lmPrev, lmNext] at hp_le hn_le
  dsimp only [compLmUnlinkGenProg]
  simp only [pure_bind]
  valid_prog with [clientState_compReadLMMod4GenProg 1 (by decide),
    clientState_compReadLMMod4GenProg 5 (by decide),
    clientResult_compReadLMMod4GenProg (c_base := 1) (by decide) hb hj_cap s,
    clientResult_compReadLMMod4GenProg (c_base := 5) (by decide) hb hj_cap s]
  · exact validProg_compReadLMMod4Gen (by decide) ⟨henv, hb, hj_cap⟩
  · exact validProg_compReadLMMod4Gen (by decide) ⟨henv, hb, hj_cap⟩
  · exact validProg_compWriteLMMod4Gen (by decide)
      ⟨henv, by simp only [cpN_mk]; exact ⟨hb, by omega⟩⟩
  · exact validProg_compWriteLMHeadGen ⟨henv, hb, hm⟩
  · refine validProg_compWriteLMMod4Gen (by decide)
      ⟨henv.of_frontier ?_, by simp only [cpN_mk]; exact ⟨hb, by omega⟩⟩
    split_ifs <;> simp only [frontier_compWriteLMMod4GenProg,
      frontier_compWriteLMHeadGenProg]

/-- Conditionally prepend `j_new` to micro-chain `(b, m)` when `j_new < min N (effBucketCap N)`. -/
def compPrependIfIndexedGenProg : ((CompParams × ℕ) × (ℕ × ℕ)) × ℕ → Memory.Prog Unit
  | (((cp, metaBase), (b, m)), j_new) => do
    let cap ← pure (cpMinCap cp)
    if j_new < cap then
      compLmPrependGenProg (((cp, metaBase), (b, m)), j_new)
    else
      pure ()

theorem memoryCost_compPrependIfIndexedGenProg_le
    (d : ((CompParams × ℕ) × (ℕ × ℕ)) × ℕ) (s : Memory.State) :
    memoryCost (compPrependIfIndexedGenProg d) s ≤ 18 := by
  rcases d with ⟨⟨⟨cp, metaBase⟩, ⟨b, m⟩⟩, j_new⟩
  have := memoryCost_compLmPrependGenProg_le (((cp, metaBase), (b, m)), j_new) s
  prog_cost [compPrependIfIndexedGenProg]

/-- Precondition for `compPrependIfIndexedGenProg`. -/
@[expose] def CompPrependIfIndexedPre (w : ℕ) :
    ((CompParams × ℕ) × (ℕ × ℕ)) × ℕ → Memory.State → Prop
  | (((cp, metaBase), (b, m)), _j_new), s =>
    ∃ U V N,
      0 < w ∧ 0 < N ∧ N ≤ U ∧ U < 2 ^ w ∧ V ≤ 2 ^ w ∧
      cp = mkCompParams U V w N ∧
      metaBase + offCompItems U w N ≤ s.frontier ∧
      b < numBuckets N ∧
      m < numMicroPerBucket N ∧
      lmHead N (compLmAt metaBase U w N s.mem) b m ≤ effBucketCap N

theorem compPrependIfIndexedGenProg_effect {metaBase itemBase U V w N m_cap b m j_new : ℕ}
    {s_fix s : Memory.State}
    (hw : 0 < w) (hitem : metaBase + offCompItems U w N ≤ itemBase)
    (hcpl : FixedCoupled metaBase itemBase U V w N s_fix s)
    (hb : b < numBuckets N) (hm : m < numMicroPerBucket N)
    (hold : lmHead N (compLmAt metaBase U w N s.mem) b m ≤ effBucketCap N) :
    let s' := (Memory.spec 0).clientState s
      (compPrependIfIndexedGenProg (((mkCompParams U V w N, metaBase), (b, m)), j_new))
    let s_fix' := (Memory.spec 0).clientState s_fix
      (prependIfIndexedProg U V (ghostW w) N (epochHashSpace U (ghostW w) N) (((0, b), m), j_new))
    CompOpFrame metaBase itemBase U V w N m_cap s s' ∧
    FixedCoupled metaBase itemBase U V w N s_fix' s' := by
  change CompOpFrame _ _ _ _ _ _ _ _ _ ∧ FixedCoupled _ _ _ _ _ _ _ _
  dsimp only [compPrependIfIndexedGenProg, prependIfIndexedProg, prependIfIndexedGenProg,
    cpMinCap_mk]
  simp only [p_minCap_mk, lmPrependGenProg_mk, pure_bind]
  split_ifs with hlt
  · obtain ⟨hj_N, hj_cap⟩ := lt_min_iff.mp hlt
    exact compLmPrependGenProg_effect hw hitem hcpl hb hm hj_cap hj_N hold
  · exact ⟨CompOpFrame.refl s, hcpl⟩

theorem realizesBounded_compPrependIfIndexedGen :
    RealizesBounded .exact compPrependIfIndexedGenProg
      (WordEncoding.encode (α := ((CompParams × ℕ) × (ℕ × ℕ)) × ℕ))
      (WordEncoding.encode (α := Unit))
      CompPrependIfIndexedPre (fun _ _ => 0) :=
  ((Wire.branchLtBounded Wire.id.projSnd (Wire.id.projFst.projFst.projFst.wordAt ⟨33, by decide⟩)
    realizesBounded_compLmPrependGen Wire.pureUnitBounded).congr fun _ => rfl).consequence
    (fun w d s _ _ h => by
      rcases d with ⟨⟨⟨cp, metaBase⟩, ⟨b, m⟩⟩, j_new⟩
      obtain ⟨U, V, N, hw, hN, hnU, hU, hV, rfl, hfr, hb, hm, hold⟩ := h
      split_ifs with hlt
      change j_new < cpMinCap (mkCompParams U V w N) at hlt
      simp only [cpMinCap_mk] at hlt
      exact ⟨U, V, N, hw, hN, hnU, hU, hV, rfl, hfr, hb, hm, by omega, by omega, hold⟩)
    (fun _ _ => le_rfl)

theorem validProg_compPrependIfIndexedGen {w : ℕ} {d : ((CompParams × ℕ) × (ℕ × ℕ)) × ℕ}
    {s : Memory.State} (h : CompPrependIfIndexedPre w d s) :
    ValidProg w 0 s (compPrependIfIndexedGenProg d) := by
  rcases d with ⟨⟨⟨cp, metaBase⟩, ⟨b, m⟩⟩, j_new⟩
  obtain ⟨U, V, N, hw, hN, hnU, hU, hV, rfl, hfr, hb, hm, hold⟩ := h
  dsimp only [compPrependIfIndexedGenProg, cpMinCap_mk]; simp only [pure_bind]
  exact validProg_ite
    (fun hlt => validProg_compLmPrependGen
      ⟨U, V, N, hw, hN, hnU, hU, hV, rfl, hfr, hb, hm, by omega, by omega, hold⟩)
    (fun _ => validProg_pure ())

/-- Conditionally unlink `j_del` from micro-chain `(b, m)` when `j_del < min N (effBucketCap N)`. -/
def compUnlinkIfIndexedGenProg : ((CompParams × ℕ) × (ℕ × ℕ)) × ℕ → Memory.Prog Unit
  | (((cp, metaBase), (b, m)), j_del) => do
    let cap ← pure (cpMinCap cp)
    if j_del < cap then
      compLmUnlinkGenProg (((cp, metaBase), (b, m)), j_del)
    else
      pure ()

theorem memoryCost_compUnlinkIfIndexedGenProg_le
    (d : ((CompParams × ℕ) × (ℕ × ℕ)) × ℕ) (s : Memory.State) :
    memoryCost (compUnlinkIfIndexedGenProg d) s ≤ 12 := by
  rcases d with ⟨⟨⟨cp, metaBase⟩, ⟨b, m⟩⟩, j_del⟩
  have := memoryCost_compLmUnlinkGenProg_le (((cp, metaBase), (b, m)), j_del) s
  prog_cost [compUnlinkIfIndexedGenProg]

/-- Precondition for `compUnlinkIfIndexedGenProg`. -/
@[expose] def CompUnlinkIfIndexedPre (w : ℕ) :
    ((CompParams × ℕ) × (ℕ × ℕ)) × ℕ → Memory.State → Prop
  | (((cp, metaBase), (b, m)), j_del), s =>
    ∃ U V N,
      0 < w ∧ 0 < N ∧ N ≤ U ∧ U < 2 ^ w ∧ V ≤ 2 ^ w ∧
      cp = mkCompParams U V w N ∧
      metaBase + offCompItems U w N ≤ s.frontier ∧
      b < numBuckets N ∧
      m < numMicroPerBucket N ∧
      (j_del < effBucketCap N →
        lmPrev N (compLmAt metaBase U w N s.mem) b j_del ≤ effBucketCap N ∧
        lmNext N (compLmAt metaBase U w N s.mem) b j_del ≤ effBucketCap N)

theorem compUnlinkIfIndexedGenProg_effect {metaBase itemBase U V w N m_cap b m j_del : ℕ}
    {s_fix s : Memory.State}
    (hw : 0 < w) (hitem : metaBase + offCompItems U w N ≤ itemBase)
    (hcpl : FixedCoupled metaBase itemBase U V w N s_fix s)
    (hb : b < numBuckets N) (hm : m < numMicroPerBucket N)
    (hbounds : j_del < effBucketCap N →
      lmPrev N (compLmAt metaBase U w N s.mem) b j_del ≤ effBucketCap N ∧
      lmNext N (compLmAt metaBase U w N s.mem) b j_del ≤ effBucketCap N) :
    let s' := (Memory.spec 0).clientState s
      (compUnlinkIfIndexedGenProg (((mkCompParams U V w N, metaBase), (b, m)), j_del))
    let s_fix' := (Memory.spec 0).clientState s_fix
      (unlinkIfIndexedProg U V (ghostW w) N (epochHashSpace U (ghostW w) N) (((0, b), m), j_del))
    CompOpFrame metaBase itemBase U V w N m_cap s s' ∧
    FixedCoupled metaBase itemBase U V w N s_fix' s' := by
  change CompOpFrame _ _ _ _ _ _ _ _ _ ∧ FixedCoupled _ _ _ _ _ _ _ _
  dsimp only [compUnlinkIfIndexedGenProg, unlinkIfIndexedProg, unlinkIfIndexedGenProg, cpMinCap_mk]
  simp only [p_minCap_mk, lmUnlinkGenProg_mk, pure_bind]
  split_ifs with hlt
  · have hj_cap : j_del < effBucketCap N := (lt_min_iff.mp hlt).2
    obtain ⟨hp_le, hn_le⟩ := hbounds hj_cap
    exact compLmUnlinkGenProg_effect hw hitem hcpl hb hm hj_cap hp_le hn_le
  · exact ⟨CompOpFrame.refl s, hcpl⟩

theorem realizesBounded_compUnlinkIfIndexedGen :
    RealizesBounded .exact compUnlinkIfIndexedGenProg
      (WordEncoding.encode (α := ((CompParams × ℕ) × (ℕ × ℕ)) × ℕ))
      (WordEncoding.encode (α := Unit))
      CompUnlinkIfIndexedPre (fun _ _ => 0) :=
  ((Wire.branchLtBounded Wire.id.projSnd (Wire.id.projFst.projFst.projFst.wordAt ⟨33, by decide⟩)
    realizesBounded_compLmUnlinkGen Wire.pureUnitBounded).congr fun _ => rfl).consequence
    (fun w d s _ _ h => by
      rcases d with ⟨⟨⟨cp, metaBase⟩, ⟨b, m⟩⟩, j_del⟩
      obtain ⟨U, V, N, hw, hN, hnU, hU, hV, rfl, hfr, hb, hm, hbounds⟩ := h
      split_ifs with hlt
      change j_del < cpMinCap (mkCompParams U V w N) at hlt
      simp only [cpMinCap_mk] at hlt
      have hj_cap : j_del < effBucketCap N := by omega
      obtain ⟨hp_le, hn_le⟩ := hbounds hj_cap
      exact ⟨U, V, N, hw, hN, hnU, hU, hV, rfl, hfr, hb, hm, hj_cap, hp_le, hn_le⟩)
    (fun _ _ => le_rfl)

theorem validProg_compUnlinkIfIndexedGen {w : ℕ} {d : ((CompParams × ℕ) × (ℕ × ℕ)) × ℕ}
    {s : Memory.State} (h : CompUnlinkIfIndexedPre w d s) :
    ValidProg w 0 s (compUnlinkIfIndexedGenProg d) := by
  rcases d with ⟨⟨⟨cp, metaBase⟩, ⟨b, m⟩⟩, j_del⟩
  obtain ⟨U, V, N, hw, hN, hnU, hU, hV, rfl, hfr, hb, hm, hbounds⟩ := h
  dsimp only [compUnlinkIfIndexedGenProg, cpMinCap_mk]; simp only [pure_bind]
  exact validProg_ite
    (fun hlt => by
      have hj_cap : j_del < effBucketCap N := by omega
      obtain ⟨hp_le, hn_le⟩ := hbounds hj_cap
      exact validProg_compLmUnlinkGen
        ⟨U, V, N, hw, hN, hnU, hU, hV, rfl, hfr, hb, hm, hj_cap, hp_le, hn_le⟩)
    (fun _ => validProg_pure ())

/-! ## Section 2: Phase 1 Micro-Chain Search (`compSearchMicroChainGenProg`) -/

theorem clientResult_denseOfPhys_slotOf {metaBase itemBase U V w N m_items b j : ℕ}
    {s_fix s : Memory.State}
    (hcpl : FixedCoupled metaBase itemBase U V w N s_fix s)
    (_henv : CompEpochEnv U V w N metaBase itemBase m_items s)
    (hslot : SlotStoreInv N (compGmAt metaBase U w N s.mem))
    (hb : b < numBuckets N) (hj : j < bCount N (compGmAt metaBase U w N s.mem) b) :
    (Memory.spec 0).clientResult s
        (denseOfPhysGenProg ((mkCompParams U V w N, metaBase),
          slotOf N (compGmAt metaBase U w N s.mem) b j)) =
      denseOfPhys N (compGmAt metaBase U w N s.mem) (compTDAt metaBase U w N s.mem)
        (slotOf N (compGmAt metaBase U w N s.mem) b j) := by
  refine clientResult_denseOfPhysGenProg fun hb_pos hg_ge => ?_
  obtain ⟨h1, h2, _⟩ := hcpl.slotOf_tail_bounds hslot hb hj hb_pos hg_ge
  exact ⟨h1, h2⟩

/-- Resolve physical slot `phys` through `denseOfPhysGenProg` and read its dense quotient. -/
def compReadPhysQuotGenProg : (CompParams × (ℕ × ℕ)) × ℕ → Memory.Prog ℕ
  | ((cp, (metaBase, itemBase)), phys) => do
    let d_idx ← denseOfPhysGenProg ((cp, metaBase), phys)
    readCompQuotGenProg ((cp, itemBase), d_idx)

@[simp] theorem clientState_compReadPhysQuotGenProg
    (d : (CompParams × (ℕ × ℕ)) × ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (compReadPhysQuotGenProg d) = s := by
  rcases d with ⟨⟨cp, ⟨metaBase, itemBase⟩⟩, phys⟩
  dsimp only [compReadPhysQuotGenProg]
  simp only [StateTransitionSpec.clientState_bind,
    clientState_denseOfPhysGenProg, clientState_readCompQuotGenProg]

theorem memoryCost_compReadPhysQuotGenProg_le
    (d : (CompParams × (ℕ × ℕ)) × ℕ) (s : Memory.State) :
    memoryCost (compReadPhysQuotGenProg d) s ≤ 6 := by
  rcases d with ⟨⟨cp, ⟨metaBase, itemBase⟩⟩, phys⟩
  have := memoryCost_denseOfPhysGenProg_le ((cp, metaBase), phys) s
  prog_cost [compReadPhysQuotGenProg, clientState_denseOfPhysGenProg,
    memoryCost_readCompQuotGenProg]

theorem clientResult_compReadPhysQuot_slotOf {metaBase itemBase U V w N m_items b j : ℕ}
    {s_fix s : Memory.State}
    (hcpl : FixedCoupled metaBase itemBase U V w N s_fix s)
    (henv : CompEpochEnv U V w N metaBase itemBase m_items s)
    (hslot : SlotStoreInv N (compGmAt metaBase U w N s.mem))
    (hm_items : epochTotalSlots N (compGmAt metaBase U w N s.mem) ≤ m_items)
    (hb : b < numBuckets N) (hj : j < bCount N (compGmAt metaBase U w N s.mem) b) :
    (Memory.spec 0).clientResult s
        (compReadPhysQuotGenProg ((mkCompParams U V w N, (metaBase, itemBase)),
          slotOf N (compGmAt metaBase U w N s.mem) b j)) =
      quotAt 0 U (ghostW w) N (epochHashSpace U (ghostW w) N) s_fix.mem
        (slotOf N (compGmAt metaBase U w N s.mem) b j) := by
  obtain ⟨hd_lt, hq_eq, _⟩ := hcpl.quot_val_at_slotOf hslot hm_items hb hj
  dsimp only [compReadPhysQuotGenProg]
  rw [prog_clientResult_bind, clientResult_denseOfPhys_slotOf hcpl henv hslot hb hj,
    clientState_denseOfPhysGenProg,
    clientResult_readCompQuotGenProg (lt_of_lt_of_le hd_lt hm_items), hq_eq]

/-- Precondition for `compReadPhysQuotGenProg` and `compReadPhysValGenProg`. -/
@[expose] def CompReadPhysItemPre (w : ℕ) :
    (CompParams × (ℕ × ℕ)) × ℕ → Memory.State → Prop
  | ((cp, (metaBase, itemBase)), phys), s =>
    ∃ U V N m_items s_fix b j,
      cp = mkCompParams U V w N ∧
      CompEpochEnv U V w N metaBase itemBase m_items s ∧
      FixedCoupled metaBase itemBase U V w N s_fix s ∧
      SlotStoreInv N (compGmAt metaBase U w N s.mem) ∧
      epochTotalSlots N (compGmAt metaBase U w N s.mem) ≤ m_items ∧
      b < numBuckets N ∧
      j < bCount N (compGmAt metaBase U w N s.mem) b ∧
      phys = slotOf N (compGmAt metaBase U w N s.mem) b j

private theorem compReadPhysItemPre_resolve {w : ℕ}
    {d : (CompParams × (ℕ × ℕ)) × ℕ} {s : Memory.State} (h : CompReadPhysItemPre w d s) :
    let resolve := denseOfPhysGenProg ((d.1.1, d.1.2.1), d.2)
    DenseOfPhysPre w ((d.1.1, d.1.2.1), d.2) s ∧
    ReadCompQuotPre w ((d.1.1, d.1.2.2), (Memory.spec 0).clientResult s resolve) s := by
  rcases d with ⟨⟨cp, metaBase, itemBase⟩, phys⟩
  obtain ⟨U, V, N, m_items, s_fix, b, j, rfl, henv, hcpl, hslot, hm_items, hb, hj, rfl⟩ := h
  refine ⟨hcpl.denseOfPhysPre_slotOf henv hslot hb hj, ?_⟩
  dsimp only
  rw [clientResult_denseOfPhys_slotOf hcpl henv hslot hb hj]
  obtain ⟨hd_lt, _, _⟩ := hcpl.quot_val_at_slotOf hslot hm_items hb hj
  exact ⟨m_items, henv.compItemEnv, hd_lt.trans_le hm_items⟩

private theorem realizesBounded_compReadPhysItem
    {readItem : (CompParams × ℕ) × ℕ → Memory.Prog ℕ}
    (hread : RealizesBounded .exact readItem WordEncoding.encode WordEncoding.encode
      ReadCompQuotPre (fun _ _ => 0)) :
    RealizesBounded .exact (fun d : (CompParams × (ℕ × ℕ)) × ℕ => do
      let dense ← denseOfPhysGenProg ((d.1.1, d.1.2.1), d.2)
      readItem ((d.1.1, d.1.2.2), dense))
      WordEncoding.encode WordEncoding.encode CompReadPhysItemPre (fun _ _ => 0) :=
  ((Wire.realizesBounded ((Wire.id.projFst.projFst.prod Wire.id.projFst.projSnd.projFst).prod
    Wire.id.projSnd) realizesBounded_denseOfPhysGen).bind₀
    (Wire.realizesBounded ((Wire.id.projFst.projFst.projFst.prod
      Wire.id.projFst.projFst.projSnd.projSnd).prod Wire.id.projSnd) hread)).consequence
    (fun _ d s _ _ h => ⟨(compReadPhysItemPre_resolve h).1, by
      rw [clientState_denseOfPhysGenProg]
      exact (compReadPhysItemPre_resolve h).2⟩) (fun _ _ => le_rfl)

private theorem validProg_compReadPhysItem {readItem : (CompParams × ℕ) × ℕ → Memory.Prog ℕ}
    (hread : ∀ {w d s}, ReadCompQuotPre w d s → ValidProg w 0 s (readItem d))
    {w : ℕ} {d : (CompParams × (ℕ × ℕ)) × ℕ} {s : Memory.State}
    (h : CompReadPhysItemPre w d s) :
    ValidProg w 0 s (do
      let dense ← denseOfPhysGenProg ((d.1.1, d.1.2.1), d.2)
      readItem ((d.1.1, d.1.2.2), dense)) := by
  obtain ⟨hresolve, hitem⟩ := compReadPhysItemPre_resolve h
  refine validProg_bind (validProg_denseOfPhysGen hresolve) ?_
  rw [clientState_denseOfPhysGenProg]
  exact hread hitem

theorem realizesBounded_compReadPhysQuotGen :
    RealizesBounded .exact compReadPhysQuotGenProg
      (WordEncoding.encode (α := (CompParams × (ℕ × ℕ)) × ℕ))
      (WordEncoding.encode (α := ℕ))
      CompReadPhysItemPre (fun _ _ => 0) :=
  realizesBounded_compReadPhysItem realizesBounded_readCompQuotGen

theorem validProg_compReadPhysQuotGen {w : ℕ} {d : (CompParams × (ℕ × ℕ)) × ℕ}
    {s : Memory.State} (h : CompReadPhysItemPre w d s) :
    ValidProg w 0 s (compReadPhysQuotGenProg d) :=
  validProg_compReadPhysItem validProg_readCompQuotGen h

/-- Resolve physical slot `phys` through `denseOfPhysGenProg` and read its dense value. -/
private def compReadPhysValGenProg : (CompParams × (ℕ × ℕ)) × ℕ → Memory.Prog ℕ
  | ((cp, (metaBase, itemBase)), phys) => do
    let d_idx ← denseOfPhysGenProg ((cp, metaBase), phys)
    readCompValGenProg ((cp, itemBase), d_idx)

private theorem clientState_compReadPhysValGenProg
    (d : (CompParams × (ℕ × ℕ)) × ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (compReadPhysValGenProg d) = s := by
  rcases d with ⟨⟨cp, ⟨metaBase, itemBase⟩⟩, phys⟩
  dsimp only [compReadPhysValGenProg]
  simp only [StateTransitionSpec.clientState_bind,
    clientState_denseOfPhysGenProg, clientState_readCompValGenProg]

private theorem memoryCost_compReadPhysValGenProg_le
    (d : (CompParams × (ℕ × ℕ)) × ℕ) (s : Memory.State) :
    memoryCost (compReadPhysValGenProg d) s ≤ 6 := by
  rcases d with ⟨⟨cp, ⟨metaBase, itemBase⟩⟩, phys⟩
  have := memoryCost_denseOfPhysGenProg_le ((cp, metaBase), phys) s
  prog_cost [compReadPhysValGenProg, clientState_denseOfPhysGenProg,
    memoryCost_readCompValGenProg]

private theorem clientResult_compReadPhysVal_slotOf {metaBase itemBase U V w N m_items b j : ℕ}
    {s_fix s : Memory.State}
    (hcpl : FixedCoupled metaBase itemBase U V w N s_fix s)
    (henv : CompEpochEnv U V w N metaBase itemBase m_items s)
    (hslot : SlotStoreInv N (compGmAt metaBase U w N s.mem))
    (hm_items : epochTotalSlots N (compGmAt metaBase U w N s.mem) ≤ m_items)
    (hb : b < numBuckets N) (hj : j < bCount N (compGmAt metaBase U w N s.mem) b) :
    (Memory.spec 0).clientResult s
        (compReadPhysValGenProg ((mkCompParams U V w N, (metaBase, itemBase)),
          slotOf N (compGmAt metaBase U w N s.mem) b j)) =
      valAt 0 U V (ghostW w) N (epochHashSpace U (ghostW w) N) s_fix.mem
        (slotOf N (compGmAt metaBase U w N s.mem) b j) := by
  obtain ⟨hd_lt, _, hv_eq⟩ := hcpl.quot_val_at_slotOf hslot hm_items hb hj
  dsimp only [compReadPhysValGenProg]
  rw [prog_clientResult_bind, clientResult_denseOfPhys_slotOf hcpl henv hslot hb hj,
    clientState_denseOfPhysGenProg,
    clientResult_readCompValGenProg (lt_of_lt_of_le hd_lt hm_items), hv_eq]

private theorem realizesBounded_compReadPhysValGen :
    RealizesBounded .exact compReadPhysValGenProg
      (WordEncoding.encode (α := (CompParams × (ℕ × ℕ)) × ℕ))
      (WordEncoding.encode (α := ℕ))
      CompReadPhysItemPre (fun _ _ => 0) :=
  realizesBounded_compReadPhysItem realizesBounded_readCompValGen

private theorem validProg_compReadPhysValGen {w : ℕ} {d : (CompParams × (ℕ × ℕ)) × ℕ}
    {s : Memory.State} (h : CompReadPhysItemPre w d s) :
    ValidProg w 0 s (compReadPhysValGenProg d) :=
  validProg_compReadPhysItem validProg_readCompValGen h

private def compMicroFetchProg : ((CompParams × ℕ) × ℕ) × ℕ → Memory.Prog (ℕ × ℕ)
  | (((cp, metaBase), b), j) => do
    let next_ptr ← compReadLMMod4GenProg 5 (by decide) ((cp, metaBase), (b, j))
    let phys ← compResolveIndexedSlotGenProg (((cp, metaBase), b), j)
    pure (next_ptr, phys)

@[simp] private theorem clientState_compMicroFetchProg
    (d : ((CompParams × ℕ) × ℕ) × ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (compMicroFetchProg d) = s := by
  rcases d with ⟨⟨⟨cp, metaBase⟩, b⟩, j⟩
  dsimp only [compMicroFetchProg]
  simp only [StateTransitionSpec.clientState_bind,
    clientState_compReadLMMod4GenProg, clientState_compResolveIndexedSlotGenProg,
    StateTransitionSpec.clientState_pure]

private theorem clientResult_compMicroFetchProg {U V w N metaBase b j : ℕ} {s : Memory.State}
    (hslot : SlotStoreInv N (compGmAt metaBase U w N s.mem))
    (hb : b < numBuckets N)
    (hj_bc : j < bCount N (compGmAt metaBase U w N s.mem) b)
    (hj_cap : j < effBucketCap N) :
    (Memory.spec 0).clientResult s
        (compMicroFetchProg (((mkCompParams U V w N, metaBase), b), j)) =
      (lmNext N (compLmAt metaBase U w N s.mem) b j,
       slotOf N (compGmAt metaBase U w N s.mem) b j) := by
  dsimp only [compMicroFetchProg]
  rw [prog_clientResult_bind, clientResult_compReadLMMod4GenProg (by decide) hb hj_cap s,
    clientState_compReadLMMod4GenProg,
    prog_clientResult_bind, clientResult_compResolveIndexedSlotGenProg hslot hb hj_bc hj_cap,
    clientState_compResolveIndexedSlotGenProg, prog_clientResult_pure]
  rfl

private theorem realizesBounded_compMicroFetch :
    RealizesBounded .exact compMicroFetchProg
      (WordEncoding.encode (α := ((CompParams × ℕ) × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ × ℕ))
      CompResolveIndexedSlotPre (fun _ _ => 0) :=
  (((Wire.realizesBounded (Wire.id.projFst.projFst.prod (Wire.id.projFst.projSnd.prod
    Wire.id.projSnd))
    (realizesBounded_compReadLMMod4Gen (c_base := 5) (by decide))).bind₀
    ((Wire.realizesBounded Wire.id.projFst realizesBounded_compResolveIndexedSlotGen).bind₀
      (Wire.pureBounded (Wire.id.projFst.projSnd.prod Wire.id.projSnd)))).congr fun _ =>
        rfl).consequence
    (fun _ d s _ _ h => by
      rcases d with ⟨⟨⟨cp, metaBase⟩, b⟩, j⟩
      obtain ⟨U, V, N, hw, hN, hnU, hU, hV, rfl, hfr, hslot, hb, hj_bc, hj_cap⟩ := h
      exact ⟨⟨⟨U, V, N, hw, hN, hnU, hU, hV, rfl, hfr⟩, hb, hj_cap⟩, by
        rw [clientState_compReadLMMod4GenProg]
        exact ⟨U, V, N, hw, hN, hnU, hU, hV, rfl, hfr, hslot, hb, hj_bc, hj_cap⟩, trivial⟩)
    (fun _ _ => le_rfl)

private theorem validProg_compMicroFetch {w : ℕ} {d : ((CompParams × ℕ) × ℕ) × ℕ}
    {s : Memory.State} (h : CompResolveIndexedSlotPre w d s) :
    ValidProg w 0 s (compMicroFetchProg d) := by
  rcases d with ⟨⟨⟨cp, metaBase⟩, b⟩, j⟩
  obtain ⟨U, V, N, hw, hN, hnU, hU, hV, rfl, hfr, hslot, hb, hj_bc, hj_cap⟩ := h
  dsimp only [compMicroFetchProg]
  valid_prog with [clientState_compReadLMMod4GenProg 5 (by decide)]
  · exact validProg_compReadLMMod4Gen (by decide)
      ⟨⟨U, V, N, hw, hN, hnU, hU, hV, rfl, hfr⟩, hb, hj_cap⟩
  · exact validProg_compResolveIndexedSlotGen
      ⟨U, V, N, hw, hN, hnU, hU, hV, rfl, hfr, hslot, hb, hj_bc, hj_cap⟩

/-- Context type `(((cp, (metaBase, itemBase)), (b, q_target)), z0)` for `compMicroLoopGenProg`. -/
private abbrev CompMicroCtx : Type := ((CompParams × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ

/-- Accumulator type `(((ptr, found), j_found), phys_found)` for `compMicroLoopGenProg`. -/
private abbrev CompMicroAcc : Type := ((ℕ × ℕ) × ℕ) × ℕ

/-- Single step of compacted Phase 1 micro-chain traversal (`¬ReadsWidth`). -/
private def compMicroStepGenProg : CompMicroCtx × CompMicroAcc → Memory.Prog CompMicroAcc
  | ((((cp, (metaBase, itemBase)), (b, q_target)), _z0),
     (((ptr, _found), j_found), phys_found)) => do
    let j ← pure (ptr - 1)
    let np ← compMicroFetchProg (((cp, metaBase), b), j)
    let next_ptr ← pure np.1
    let phys ← pure np.2
    let q_val ← compReadPhysQuotGenProg ((cp, (metaBase, itemBase)), phys)
    let z0 ← pure 0
    let one ← pure 1
    if q_val = q_target then
      pure (((z0, one), j), phys)
    else
      pure (((next_ptr, z0), j_found), phys_found)

private theorem clientState_compMicroStepGenProg
    (x : CompMicroCtx × CompMicroAcc) (s : Memory.State) :
    (Memory.spec 0).clientState s (compMicroStepGenProg x) = s := by
  rcases x with ⟨⟨⟨⟨cp, ⟨metaBase, itemBase⟩⟩, ⟨b, q_target⟩⟩, z0⟩,
    ⟨⟨⟨ptr, found⟩, j_found⟩, phys_found⟩⟩
  dsimp only [compMicroStepGenProg]
  simp only [pure_bind, StateTransitionSpec.clientState_bind,
    clientState_compMicroFetchProg, clientState_compReadPhysQuotGenProg]
  split_ifs <;> rfl

private theorem memoryCost_compMicroStepGenProg_pos
    (x : CompMicroCtx × CompMicroAcc) (s : Memory.State) :
    1 ≤ memoryCost (compMicroStepGenProg x) s := by
  rcases x with ⟨⟨⟨⟨cp, ⟨metaBase, itemBase⟩⟩, ⟨b, q_target⟩⟩, z0⟩,
    ⟨⟨⟨ptr, found⟩, j_found⟩, phys_found⟩⟩
  prog_cost [compMicroStepGenProg, compMicroFetchProg, memoryCost_compReadLMMod4GenProg]

private theorem memoryCost_compMicroStepGenProg_le
    (x : CompMicroCtx × CompMicroAcc) (s : Memory.State) :
    memoryCost (compMicroStepGenProg x) s ≤ 12 := by
  rcases x with ⟨⟨⟨⟨cp, ⟨metaBase, itemBase⟩⟩, ⟨b, q_target⟩⟩, z0⟩,
    ⟨⟨⟨ptr, found⟩, j_found⟩, phys_found⟩⟩
  have h1 : memoryCost (compMicroFetchProg (((cp, metaBase), b), ptr - 1)) s ≤ 6 := by
    have := memoryCost_compResolveIndexedSlotGenProg_le (((cp, metaBase), b), ptr - 1) s
    prog_cost [compMicroFetchProg, memoryCost_compReadLMMod4GenProg,
      clientState_compReadLMMod4GenProg 5 (by decide)]
  have h2 := memoryCost_compReadPhysQuotGenProg_le ((cp, (metaBase, itemBase)),
    ((Memory.spec 0).clientResult s (compMicroFetchProg (((cp, metaBase), b), ptr - 1))).2) s
  prog_cost [compMicroStepGenProg, clientState_compMicroFetchProg,
    clientState_compMicroFetchProg]

/-- Precondition for `compMicroStepGenProg`. -/
private def CompMicroStepPre (w : ℕ) : CompMicroCtx × CompMicroAcc → Memory.State → Prop
  | ((((cp, (metaBase, itemBase)), (b, _q_target)), _z0),
     (((ptr, _found), _j_found), _phys_found)), s =>
    ∃ U V N m_items s_fix,
      cp = mkCompParams U V w N ∧
      CompEpochEnv U V w N metaBase itemBase m_items s ∧
      FixedCoupled metaBase itemBase U V w N s_fix s ∧
      SlotStoreInv N (compGmAt metaBase U w N s.mem) ∧
      epochTotalSlots N (compGmAt metaBase U w N s.mem) ≤ m_items ∧
      b < numBuckets N ∧
      0 < ptr ∧
      ptr - 1 < effBucketCap N ∧
      ptr - 1 < bCount N (compGmAt metaBase U w N s.mem) b

private theorem clientResult_compMicroStepGenProg_eq
    {metaBase itemBase U V w N m_items b q_target z0 : ℕ} {acc : CompMicroAcc}
    {s_fix s : Memory.State}
    (henv : CompEpochEnv U V w N metaBase itemBase m_items s)
    (hcpl : FixedCoupled metaBase itemBase U V w N s_fix s)
    (hslot : SlotStoreInv N (compGmAt metaBase U w N s.mem))
    (hm_items : epochTotalSlots N (compGmAt metaBase U w N s.mem) ≤ m_items)
    (hb : b < numBuckets N)
    (hstep : match acc with
      | (((ptr, _), _), _) =>
        0 < ptr ∧ ptr - 1 < effBucketCap N ∧ ptr - 1 < bCount N (compGmAt metaBase U w N s.mem) b) :
    (Memory.spec 0).clientResult s
        (compMicroStepGenProg
          ((((mkCompParams U V w N, (metaBase, itemBase)), (b, q_target)), z0), acc)) =
      (Memory.spec 0).clientResult s_fix
        (microStepProg U V (ghostW w) N (epochHashSpace U (ghostW w) N)
          ((((0, b), q_target), z0), acc)) := by
  rcases acc with ⟨⟨⟨ptr, found⟩, j_found⟩, phys_found⟩
  obtain ⟨_, hj_cap, hj_bc⟩ := hstep
  have hslot_fix : SlotStoreInv N
      (gmAt 0 U V (ghostW w) N (epochHashSpace U (ghostW w) N) s_fix.mem) := by
    rw [← hcpl.gm_eq]; exact hslot
  have hj_bc_fix : ptr - 1 <
      bCount N (gmAt 0 U V (ghostW w) N (epochHashSpace U (ghostW w) N) s_fix.mem) b := by
    rw [← hcpl.gm_eq]; exact hj_bc
  have hres_fix := clientResult_microStepProg
    (x := ((((0, b), q_target), z0), (((ptr, found), j_found), phys_found))) s_fix
    hslot_fix hb hj_bc_fix hj_cap
  dsimp only [compMicroStepGenProg]
  simp only [pure_bind]
  rw [prog_clientResult_bind, clientResult_compMicroFetchProg hslot hb hj_bc hj_cap,
    clientState_compMicroFetchProg]
  dsimp only
  rw [prog_clientResult_bind,
    clientResult_compReadPhysQuot_slotOf hcpl henv hslot hm_items hb hj_bc,
    clientState_compReadPhysQuotGenProg, hres_fix]
  dsimp only
  simp only [← hcpl.lm_eq, ← hcpl.gm_eq]
  split_ifs <;> rfl

private theorem realizesBounded_compMicroStepGen :
    RealizesBounded .exact compMicroStepGenProg
      (appendWords (WordEncoding.encode (α := CompMicroCtx))
        (WordEncoding.encode (α := CompMicroAcc)))
      (WordEncoding.encode (α := CompMicroAcc))
      CompMicroStepPre (fun _ _ => 0) :=
  ((rb_bindSub1 (Wire.id (ε := CompMicroCtx × CompMicroAcc) |>.projSnd |>.projFst |>.projFst
    |>.projFst)
    ((Wire.realizesBounded (((Wire.id.projFst.projFst.projFst.projFst.projFst.prod
      Wire.id.projFst.projFst.projFst.projFst.projSnd.projFst).prod
      Wire.id.projFst.projFst.projFst.projSnd.projFst).prod Wire.id.projSnd)
      realizesBounded_compMicroFetch).bind₀
      ((Wire.realizesBounded (Wire.id.projFst.projFst.projFst.projFst.projFst.prod
        Wire.id.projSnd.projSnd)
        realizesBounded_compReadPhysQuotGen).bind₀
        (Wire.bindConstBounded 0 (Wire.bindConstBounded 1
          (Wire.branchEqBounded Wire.id.projFst.projFst.projSnd
            Wire.id.projFst.projFst.projFst.projFst.projFst.projFst.projFst.projSnd.projSnd
            (Wire.pureBounded (((Wire.id.projFst.projSnd.prod Wire.id.projSnd).prod
              Wire.id.projFst.projFst.projFst.projFst.projSnd).prod
              Wire.id.projFst.projFst.projFst.projSnd.projSnd))
            (Wire.pureBounded (((Wire.id.projFst.projFst.projFst.projSnd.projFst.prod
              Wire.id.projFst.projSnd).prod
              Wire.id.projFst.projFst.projFst.projFst.projFst.projSnd.projFst.projSnd).prod
              Wire.id.projFst.projFst.projFst.projFst.projFst.projSnd.projSnd)))))))).congr fun _ =>
                rfl).consequence
    (fun w d s _ hmem h => by
      rcases d with ⟨⟨⟨⟨cp, ⟨metaBase, itemBase⟩⟩, ⟨b, q_target⟩⟩, z0⟩,
        ⟨⟨⟨ptr, found⟩, j_found⟩, phys_found⟩⟩
      obtain ⟨U, V, N, m_items, s_fix, rfl, henv, hcpl, hslot, hm_items,
        hb, hptr_pos, hj_cap, hj_bc⟩ := h
      have hfit_meta : Fits w (metaBase + offCompItems U w N) :=
        lt_of_le_of_lt henv.meta_le_frontier hmem.frontier_fits
      refine ⟨hptr_pos,
        ⟨U, V, N, henv.pos_w, henv.pos_N, henv.le_U, henv.lt_pow_U, henv.le_pow_V,
          rfl, henv.meta_le_frontier, hslot, hb, hj_bc, hj_cap⟩,
        ?_, Nat.two_pow_pos w, fits_const_of_offCompItems hfit_meta (by decide), by split_ifs⟩
      rw [clientState_compMicroFetchProg, clientResult_compMicroFetchProg hslot hb hj_bc hj_cap]
      exact ⟨U, V, N, m_items, s_fix, b, ptr - 1, rfl, henv, hcpl, hslot, hm_items,
        hb, hj_bc, rfl⟩) (fun _ _ => le_rfl)

private theorem validProg_compMicroStepGen
    {w : ℕ} {x : CompMicroCtx × CompMicroAcc} {s : Memory.State}
    (h : CompMicroStepPre w x s) : ValidProg w 0 s (compMicroStepGenProg x) := by
  rcases x with ⟨⟨⟨⟨cp, ⟨metaBase, itemBase⟩⟩, ⟨b, q_target⟩⟩, z0⟩,
    ⟨⟨⟨ptr, found⟩, j_found⟩, phys_found⟩⟩
  obtain ⟨U, V, N, m_items, s_fix, rfl, henv, hcpl, hslot, hm_items,
    hb, _hptr_pos, hj_cap, hj_bc⟩ := h
  dsimp only [compMicroStepGenProg]
  simp only [pure_bind]
  valid_prog with [clientState_compMicroFetchProg,
    clientResult_compMicroFetchProg hslot hb hj_bc hj_cap]
  · exact validProg_compMicroFetch
      ⟨U, V, N, henv.pos_w, henv.pos_N, henv.le_U, henv.lt_pow_U, henv.le_pow_V,
        rfl, henv.meta_le_frontier, hslot, hb, hj_bc, hj_cap⟩
  · exact validProg_compReadPhysQuotGen
      ⟨U, V, N, m_items, s_fix, b, ptr - 1, rfl, henv, hcpl, hslot, hm_items, hb, hj_bc, rfl⟩

/-- Native loop guard for `compMicroLoopGenProg`: tests `z0 < ptr` (`word 40 < word 41`). -/
private def compMicroLoopGuard (d : CompMicroCtx) (a : CompMicroAcc) : Prop :=
  test (Cond.lt (40 : Fin 45) (41 : Fin 45))
    ((appendWords (WordEncoding.encode (α := CompMicroCtx))
      (WordEncoding.encode (α := CompMicroAcc))) (d, a))

private instance (d : CompMicroCtx) (a : CompMicroAcc) : Decidable (compMicroLoopGuard d a) := by
  unfold compMicroLoopGuard; infer_instance

@[simp] private theorem compMicroLoopGuard_iff
    (cp : CompParams) (metaBase itemBase b q_target z0 ptr found j_found phys_found : ℕ) :
    compMicroLoopGuard (((cp, (metaBase, itemBase)), (b, q_target)), z0)
      (((ptr, found), j_found), phys_found) ↔ z0 < ptr := Iff.rfl

/-- Ghost step-count bound for `compMicroLoopGenProg`. -/
private def compMicroCutoff : CompMicroCtx × CompMicroAcc → ℕ
  | ((((cp, _), _), _), _) => effBucketCap (cpN cp)

/-- Phase 1 bounded while loop over a micro-bucket chain on compacted metadata. -/
private def compMicroLoopGenProg (x : CompMicroCtx × CompMicroAcc) : Memory.Prog CompMicroAcc :=
  boundedWhile compMicroLoopGuard compMicroStepGenProg x.1 (compMicroCutoff x) x.2

private theorem realizesBounded_compMicroLoopGen :
    RealizesBounded .exact compMicroLoopGenProg
      (appendWords (WordEncoding.encode (α := CompMicroCtx))
        (WordEncoding.encode (α := CompMicroAcc)))
      (WordEncoding.encode (α := CompMicroAcc))
      (fun w x s => whileSafe compMicroLoopGuard compMicroStepGenProg CompMicroStepPre w
        x.1 (compMicroCutoff x) x.2 s)
      (fun _ _ => 0) :=
  RealizesBounded.while₀
    (WordEncoding.encode (α := CompMicroCtx))
    (WordEncoding.encode (α := CompMicroAcc))
    (Cond.lt (40 : Fin 45) (41 : Fin 45))
    compMicroCutoff
    realizesBounded_compMicroStepGen
    memoryCost_compMicroStepGenProg_pos

private theorem boundedWhile_compMicroStep_spec
    {metaBase itemBase U V w N m_items b q_target prev_ptr : ℕ}
    {L : List ℕ} {k ptr found j_found phys_found : ℕ} {s_fix s : Memory.State}
    (henv : CompEpochEnv U V w N metaBase itemBase m_items s)
    (hcpl : FixedCoupled metaBase itemBase U V w N s_fix s)
    (hslot : SlotStoreInv N (compGmAt metaBase U w N s.mem))
    (hm_items : epochTotalSlots N (compGmAt metaBase U w N s.mem) ≤ m_items)
    (hb : b < numBuckets N)
    (hchain : IsDLChainAux N prev_ptr
      (lmPrev N (compLmAt metaBase U w N s.mem) b)
      (lmNext N (compLmAt metaBase U w N s.mem) b) L)
    (hc_lt : ∀ j ∈ L, j < bCount N (compGmAt metaBase U w N s.mem) b)
    (hk : L.length ≤ k)
    (hptr : ptr = (L.head?.map (· + 1)).getD 0) :
    let d : CompMicroCtx := (((mkCompParams U V w N, (metaBase, itemBase)), (b, q_target)), 0)
    let d_fix := (((0, b), q_target), 0)
    let a : CompMicroAcc := (((ptr, found), j_found), phys_found)
    let prog := boundedWhile compMicroLoopGuard compMicroStepGenProg d k a
    let prog_fix := boundedWhile microLoopGuard
      (microStepProg U V (ghostW w) N (epochHashSpace U (ghostW w) N)) d_fix k a
    (Memory.spec 0).clientState s prog = s ∧
    (Memory.spec 0).clientResult s prog = (Memory.spec 0).clientResult s_fix prog_fix ∧
    memoryCost prog s ≤ 12 * L.length ∧
    whileSafe compMicroLoopGuard compMicroStepGenProg CompMicroStepPre w d k a s := by
  induction L generalizing k prev_ptr ptr found j_found phys_found with
  | nil =>
    intro d d_fix a prog prog_fix
    simp only [List.head?_nil, Option.map_none, Option.getD_none] at hptr
    subst hptr
    rcases k with _ | k' <;>
      refine ⟨by simp [prog, boundedWhile, d, a],
        by simp [prog, prog_fix, boundedWhile, d, d_fix, a],
        by simp [prog, boundedWhile, d, a],
        by simp [whileSafe, d, a]⟩
  | cons j rest ih =>
    intro d d_fix a prog prog_fix
    rcases k with _ | k'
    · simp at hk
    · simp only [List.head?_cons, Option.map_some, Option.getD_some] at hptr
      subst hptr
      have hg : compMicroLoopGuard d a := by simp [d, a]
      have hg_fix : microLoopGuard d_fix a := by simp [d_fix, a]
      rcases hchain with ⟨hj_cap, _, _, hnj, hrest⟩
      have hj_bc : j < bCount N (compGmAt metaBase U w N s.mem) b := hc_lt j List.mem_cons_self
      have hrest_bc : ∀ x ∈ rest, x < bCount N (compGmAt metaBase U w N s.mem) b :=
        fun x hx => hc_lt x (List.mem_cons_of_mem j hx)
      have hpre : CompMicroStepPre w (d, a) s :=
        ⟨U, V, N, m_items, s_fix, rfl, henv, hcpl, hslot, hm_items, hb,
          by omega, by simpa using hj_cap, by simpa using hj_bc⟩
      have hstep_eq : (Memory.spec 0).clientResult s (compMicroStepGenProg (d, a)) =
          (Memory.spec 0).clientResult s_fix
            (microStepProg U V (ghostW w) N (epochHashSpace U (ghostW w) N) (d_fix, a)) :=
        clientResult_compMicroStepGenProg_eq (q_target := q_target) (z0 := 0)
          (acc := a) henv hcpl hslot hm_items hb ⟨by omega, by simpa using hj_cap,
            by simpa using hj_bc⟩
      have hslot_fix : SlotStoreInv N
          (gmAt 0 U V (ghostW w) N (epochHashSpace U (ghostW w) N) s_fix.mem) := by
        rw [← hcpl.gm_eq]; exact hslot
      have hj_bc_fix : j <
          bCount N (gmAt 0 U V (ghostW w) N (epochHashSpace U (ghostW w) N) s_fix.mem) b := by
        rw [← hcpl.gm_eq]; exact hj_bc
      have hstep_fix := clientResult_microStepProg (x := (d_fix, a)) s_fix hslot_fix hb
        (by simpa [a] using hj_bc_fix) (by simpa [a] using hj_cap)
      simp only [d_fix, a, microStepBase, microStepBucket, microStepQuot, microStepPtr,
        microStepMatchIdx, microStepPhys, Nat.add_sub_cancel] at hstep_fix
      have hstep_st := clientState_compMicroStepGenProg (d, a) s
      have hstep_st_fix := clientState_microStepProg U V (ghostW w) N
        (epochHashSpace U (ghostW w) N) (d_fix, a) s_fix
      have hstep_cost := memoryCost_compMicroStepGenProg_le (d, a) s
      unfold prog prog_fix boundedWhile
      rw [ite_eq_left hg, ite_eq_left hg_fix,
        StateTransitionSpec.clientState_bind, StateTransitionSpec.clientResult_bind,
        StateTransitionSpec.clientResult_bind,
        memoryCost_bind_of_clientState_eq hstep_st]
      simp only [whileSafe, hg, ↓reduceIte]
      rw [hstep_st, hstep_st_fix, hstep_eq, hstep_fix]
      by_cases hmatch :
          quotAt 0 U (ghostW w) N (epochHashSpace U (ghostW w) N) s_fix.mem
            (slotOf N (gmAt 0 U V (ghostW w) N (epochHashSpace U (ghostW w) N) s_fix.mem) b j) =
          q_target
      · set a' : CompMicroAcc :=
          (((0, 1), j),
           slotOf N (gmAt 0 U V (ghostW w) N (epochHashSpace U (ghostW w) N) s_fix.mem) b j)
        have hbw0 : boundedWhile compMicroLoopGuard compMicroStepGenProg d k' a' = pure a' := by
          rcases k' with _ | k'' <;> simp [boundedWhile, d, a']
        have hbw0_fix : boundedWhile microLoopGuard
            (microStepProg U V (ghostW w) N (epochHashSpace U (ghostW w) N)) d_fix k' a' =
            pure a' := by
          rcases k' with _ | k'' <;> simp [boundedWhile, d_fix, a']
        have hws0 : whileSafe compMicroLoopGuard compMicroStepGenProg CompMicroStepPre w
            d k' a' s := by
          rcases k' with _ | k'' <;> simp [whileSafe, d, a']
        rw [ite_eq_left hmatch, hbw0, hbw0_fix]
        refine ⟨rfl, rfl, ?_, ⟨hpre, hws0⟩⟩
        simp only [memoryCost_pure, List.length_cons]
        omega
      · have hk' : rest.length ≤ k' := by simp only [List.length_cons] at hk; omega
        have hnj_fix : lmNext N (lmAt 0 U V (ghostW w) N (epochHashSpace U (ghostW w) N) s_fix.mem)
            b j = (rest.head?.map (· + 1)).getD 0 := by rw [← hcpl.lm_eq]; exact hnj
        obtain ⟨hih_st, hih_res, hih_cost, hih_safe⟩ :=
          ih hrest hrest_bc hk' hnj_fix (found := 0) (j_found := j_found) (phys_found := phys_found)
        rw [ite_eq_right hmatch]
        refine ⟨hih_st, hih_res, ?_, ⟨hpre, hih_safe⟩⟩
        simp only [List.length_cons]
        dsimp only [d] at hstep_cost hih_cost ⊢
        omega

/-- Phase 1 micro-chain search on compacted metadata:
`d = ((((cp, (metaBase, itemBase)), (b, q_target)), m))`, returning `(((0, found), j_found), phys)`.
-/
private def compSearchMicroChainGenProg :
    ((CompParams × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ → Memory.Prog CompMicroAcc
  | (((cp, (metaBase, itemBase)), (b, q_target)), m) => do
    let h0 ← compReadLMHeadGenProg ((cp, metaBase), (b, m))
    let z0 ← pure 0
    compMicroLoopGenProg
      ((((cp, (metaBase, itemBase)), (b, q_target)), z0), (((h0, z0), z0), z0))

/-- Precondition for `compSearchBucketGenProg`. -/
@[expose] def CompSearchBucketPre (w : ℕ) :
    ((CompParams × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ → Memory.State → Prop
  | (((cp, (metaBase, itemBase)), (b, _q_target)), m), s =>
    ∃ U V N m_items s_fix L,
      cp = mkCompParams U V w N ∧
      CompEpochEnv U V w N metaBase itemBase m_items s ∧
      FixedCoupled metaBase itemBase U V w N s_fix s ∧
      SlotStoreInv N (compGmAt metaBase U w N s.mem) ∧
      epochTotalSlots N (compGmAt metaBase U w N s.mem) ≤ m_items ∧
      b < numBuckets N ∧
      m < numMicroPerBucket N ∧
      IsDLChain N (lmHead N (compLmAt metaBase U w N s.mem) b m)
        (lmPrev N (compLmAt metaBase U w N s.mem) b)
        (lmNext N (compLmAt metaBase U w N s.mem) b) L ∧
      (∀ j ∈ L, j < bCount N (compGmAt metaBase U w N s.mem) b)

private theorem compSearchMicroChainGenProg_spec
    {metaBase itemBase U V w N m_items b q_target m : ℕ} {L : List ℕ} {s_fix s : Memory.State}
    (henv : CompEpochEnv U V w N metaBase itemBase m_items s)
    (hcpl : FixedCoupled metaBase itemBase U V w N s_fix s)
    (hslot : SlotStoreInv N (compGmAt metaBase U w N s.mem))
    (hm_items : epochTotalSlots N (compGmAt metaBase U w N s.mem) ≤ m_items)
    (hb : b < numBuckets N) (hm : m < numMicroPerBucket N)
    (hchain : IsDLChain N (lmHead N (compLmAt metaBase U w N s.mem) b m)
      (lmPrev N (compLmAt metaBase U w N s.mem) b)
      (lmNext N (compLmAt metaBase U w N s.mem) b) L)
    (hc_lt : ∀ j ∈ L, j < bCount N (compGmAt metaBase U w N s.mem) b) :
    let prog := compSearchMicroChainGenProg
      ((((mkCompParams U V w N, (metaBase, itemBase)), (b, q_target)), m))
    let prog_fix := searchMicroChainProg U V (ghostW w) N (epochHashSpace U (ghostW w) N)
      (((0, b), q_target), m)
    (Memory.spec 0).clientState s prog = s ∧
    (Memory.spec 0).clientResult s prog = (Memory.spec 0).clientResult s_fix prog_fix ∧
    memoryCost prog s ≤ 2 + 12 * L.length ∧
    whileSafe compMicroLoopGuard compMicroStepGenProg CompMicroStepPre w
      (((mkCompParams U V w N, (metaBase, itemBase)), (b, q_target)), 0)
      (effBucketCap N)
      (((lmHead N (compLmAt metaBase U w N s.mem) b m, 0), 0), 0) s := by
  intro prog prog_fix
  have hlen := hchain.length_le
  obtain ⟨hh_eq, hchain_aux⟩ := hchain
  obtain ⟨hst, hres, hcost, hsafe⟩ := boundedWhile_compMicroStep_spec
    (q_target := q_target) (found := 0) (j_found := 0) (phys_found := 0)
    henv hcpl hslot hm_items hb hchain_aux hc_lt hlen hh_eq
  have hh_fix : lmHead N (lmAt 0 U V (ghostW w) N (epochHashSpace U (ghostW w) N) s_fix.mem) b m =
      lmHead N (compLmAt metaBase U w N s.mem) b m := by rw [hcpl.lm_eq]
  dsimp only [prog, prog_fix, compSearchMicroChainGenProg, compMicroLoopGenProg, compMicroCutoff,
    cpN_mk]
  unfold searchMicroChainProg searchMicroChainGenProg microLoopGenProg
  simp only [lmWriteLoc, lmWriteVal, lmWriteHeadArg, microLoopCtxParams, readLMHeadGenProg_mk,
    p_nMax_mk, pure_bind, boundedWhile_microStepGenProg_mk]
  rw [StateTransitionSpec.clientState_bind, clientState_compReadLMHeadGenProg,
    clientResult_compReadLMHeadGenProg hb hm s,
    StateTransitionSpec.clientResult_bind, clientState_compReadLMHeadGenProg,
    clientResult_compReadLMHeadGenProg hb hm s,
    StateTransitionSpec.clientResult_bind, clientState_readLMHeadProg,
    clientResult_readLMHeadProg s_fix hb hm, hh_fix,
    Realization.memoryCost_bind', memoryCost_compReadLMHeadGenProg,
    clientState_compReadLMHeadGenProg, clientResult_compReadLMHeadGenProg hb hm s]
  exact ⟨hst, hres, by omega, hsafe⟩

private theorem realizesBounded_compSearchMicroChainGen :
    RealizesBounded .exact compSearchMicroChainGenProg
      (WordEncoding.encode (α := ((CompParams × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ))
      (WordEncoding.encode (α := CompMicroAcc))
      CompSearchBucketPre (fun _ _ => 0) :=
  (((Wire.realizesBounded ((Wire.id.projFst.projFst.projFst.prod
    Wire.id.projFst.projFst.projSnd.projFst).prod (Wire.id.projFst.projSnd.projFst.prod
    Wire.id.projSnd))
    realizesBounded_compReadLMHeadGen).bind₀
    (Wire.bindConstBounded 0 (Wire.realizesBounded ((Wire.id.projFst.projFst.projFst.prod
      Wire.id.projSnd).prod (((Wire.id.projFst.projSnd.prod Wire.id.projSnd).prod
      Wire.id.projSnd).prod Wire.id.projSnd))
      realizesBounded_compMicroLoopGen))).congr
    fun _ => rfl).consequence (fun w d s _ _ h => by
      rcases d with ⟨⟨⟨cp, ⟨metaBase, itemBase⟩⟩, ⟨b, q_target⟩⟩, m⟩
      obtain ⟨U, V, N, m_items, s_fix, L, rfl, henv, hcpl, hslot, hm_items,
        hb, hm, hchain, hc_lt⟩ := h
      refine ⟨⟨henv.compMetaEnv, hb, hm⟩, Nat.two_pow_pos w, ?_⟩
      dsimp only
      rw [clientState_compReadLMHeadGenProg, clientResult_compReadLMHeadGenProg hb hm s]
      simpa only [compMicroCutoff, cpN_mk] using
        (compSearchMicroChainGenProg_spec (q_target := q_target)
          henv hcpl hslot hm_items hb hm hchain hc_lt).2.2.2) (fun _ _ => le_rfl)

private theorem validProg_compSearchMicroChainGen {w : ℕ}
    {d : ((CompParams × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ} {s : Memory.State}
    (h : CompSearchBucketPre w d s) : ValidProg w 0 s (compSearchMicroChainGenProg d) := by
  rcases d with ⟨⟨⟨cp, ⟨metaBase, itemBase⟩⟩, ⟨b, q_target⟩⟩, m⟩
  obtain ⟨U, V, N, m_items, s_fix, L, rfl, henv, hcpl, hslot, hm_items,
    hb, hm, hchain, hc_lt⟩ := h
  have hsafe :=
    (compSearchMicroChainGenProg_spec (q_target := q_target)
      henv hcpl hslot hm_items hb hm hchain hc_lt).2.2.2
  dsimp only [compSearchMicroChainGenProg, compMicroLoopGenProg, compMicroCutoff, cpN_mk]
  simp only [pure_bind]
  refine validProg_bind (validProg_compReadLMHeadGen ⟨henv.compMetaEnv, hb, hm⟩) ?_
  rw [clientState_compReadLMHeadGenProg, clientResult_compReadLMHeadGenProg hb hm s]
  exact validProg_boundedWhile (effBucketCap N) _ s
    (fun _ _ hpre => validProg_compMicroStepGen hpre) hsafe

/-! ## Section 3: Phase 2 Overflow Search (`compSearchOverflowGenProg`) -/

/-- Context type `((cp, (metaBase, itemBase)), (b, q_target))` for `compOvfLoopGenProg`. -/
private abbrev CompOvfCtx : Type := (CompParams × (ℕ × ℕ)) × (ℕ × ℕ)

/-- Accumulator type `((((j, p_cur), found), j_found), phys_found)` for `compOvfLoopGenProg`. -/
private abbrev CompOvfAcc : Type := (((ℕ × ℕ) × ℕ) × ℕ) × ℕ

/-- Single step of Phase 2 overflow search on compacted metadata (`¬ReadsWidth`). -/
private def compOvfStepGenProg : CompOvfCtx × CompOvfAcc → Memory.Prog CompOvfAcc
  | (((cp, (metaBase, itemBase)), (b, q_target)),
     ((((j, p_cur), found), j_found), phys_found)) => do
    let pair ← gmResolveOvfStepProg (((cpToGmParams cp, metaBase), b), (j, p_cur))
    let phys ← pure pair.1
    let p_next ← pure pair.2
    let q_val ← compReadPhysQuotGenProg ((cp, (metaBase, itemBase)), phys)
    let j1 ← pure (j + 1)
    let z0 ← pure 0
    if found = z0 then
      if q_val = q_target then do
        let z1 ← pure 1
        pure ((((j1, p_next), z1), j), phys)
      else
        pure ((((j1, p_next), z0), j_found), phys_found)
    else
      pure ((((j1, p_next), found), j_found), phys_found)

private theorem clientState_compOvfStepGenProg (x : CompOvfCtx × CompOvfAcc) (s : Memory.State) :
    (Memory.spec 0).clientState s (compOvfStepGenProg x) = s := by
  rcases x with ⟨⟨⟨cp, ⟨metaBase, itemBase⟩⟩, ⟨b, q_target⟩⟩,
    ⟨⟨⟨⟨j, p_cur⟩, found⟩, j_found⟩, phys_found⟩⟩
  dsimp only [compOvfStepGenProg]
  simp only [pure_bind]
  rw [StateTransitionSpec.clientState_bind, clientState_gmResolveOvfStepProg,
    StateTransitionSpec.clientState_bind, clientState_compReadPhysQuotGenProg]
  split_ifs <;> rfl

private theorem memoryCost_compOvfStepGenProg_pos (x : CompOvfCtx × CompOvfAcc) (s : Memory.State) :
    1 ≤ memoryCost (compOvfStepGenProg x) s := by
  rcases x with ⟨⟨⟨cp, ⟨metaBase, itemBase⟩⟩, ⟨b, q_target⟩⟩,
    ⟨⟨⟨⟨j, p_cur⟩, found⟩, j_found⟩, phys_found⟩⟩
  have := memoryCost_gmResolveOvfStepProg_pos (((cpToGmParams cp, metaBase), b), (j, p_cur)) s
  prog_cost [compOvfStepGenProg]

private theorem memoryCost_compOvfStepGenProg_le (x : CompOvfCtx × CompOvfAcc) (s : Memory.State) :
    memoryCost (compOvfStepGenProg x) s ≤ 10 := by
  rcases x with ⟨⟨⟨cp, ⟨metaBase, itemBase⟩⟩, ⟨b, q_target⟩⟩,
    ⟨⟨⟨⟨j, p_cur⟩, found⟩, j_found⟩, phys_found⟩⟩
  have := memoryCost_gmResolveOvfStepProg_le (((cpToGmParams cp, metaBase), b), (j, p_cur)) s
  have := memoryCost_compReadPhysQuotGenProg_le ((cp, (metaBase, itemBase)),
    ((Memory.spec 0).clientResult s
      (gmResolveOvfStepProg (((cpToGmParams cp, metaBase), b), (j, p_cur)))).1) s
  prog_cost [compOvfStepGenProg, clientState_gmResolveOvfStepProg,
    clientState_compReadPhysQuotGenProg]

/-- Precondition for `compOvfStepGenProg`. -/
private def CompOvfStepPre (w : ℕ) : CompOvfCtx × CompOvfAcc → Memory.State → Prop
  | (((cp, (metaBase, itemBase)), (b, _q_target)),
     ((((j, p_cur), _found), _j_found), _phys_found)), s =>
    ∃ U V N m_items s_fix,
      cp = mkCompParams U V w N ∧
      CompEpochEnv U V w N metaBase itemBase m_items s ∧
      FixedCoupled metaBase itemBase U V w N s_fix s ∧
      SlotStoreInv N (compGmAt metaBase U w N s.mem) ∧
      epochTotalSlots N (compGmAt metaBase U w N s.mem) ≤ m_items ∧
      0 < bucketBits N ∧
      b < numBuckets N ∧
      j < bCount N (compGmAt metaBase U w N s.mem) b ∧
      (j < compGmAt metaBase U w N s.mem (gmQIdx b) * slabSize N →
        p_cur = slabPtrOf N (compGmAt metaBase U w N s.mem) b (j / slabSize N))

private theorem compResolveOvfStep_slotOf
    {metaBase U w N b j p_cur : ℕ} {s : Memory.State}
    (hb_pos : 0 < bucketBits N) (hb : b < numBuckets N)
    (hj_bc : j < bCount N (compGmAt metaBase U w N s.mem) b)
    (hslot : SlotStoreInv N (compGmAt metaBase U w N s.mem))
    (hp : j < compGmAt metaBase U w N s.mem (gmQIdx b) * slabSize N →
      p_cur = slabPtrOf N (compGmAt metaBase U w N s.mem) b (j / slabSize N)) :
    ((Memory.spec 0).clientResult s
      (gmResolveOvfStepProg (((mkGmParams w N (offCompGM U w N), metaBase), b), (j, p_cur)))).1 =
    slotOf N (compGmAt metaBase U w N s.mem) b j :=
  (clientResult_gmResolveOvfStepProg s hb_pos hb hj_bc hslot hp).1

private theorem clientResult_compOvfStepGenProg_eq
    {metaBase itemBase U V w N m_items b q_target : ℕ} {acc : CompOvfAcc}
    {s_fix s : Memory.State}
    (henv : CompEpochEnv U V w N metaBase itemBase m_items s)
    (hcpl : FixedCoupled metaBase itemBase U V w N s_fix s)
    (hslot : SlotStoreInv N (compGmAt metaBase U w N s.mem))
    (hm_items : epochTotalSlots N (compGmAt metaBase U w N s.mem) ≤ m_items)
    (hb_pos : 0 < bucketBits N) (hb : b < numBuckets N)
    (hstep : match acc with
      | ((((j, p_cur), _), _), _) =>
        j < bCount N (compGmAt metaBase U w N s.mem) b ∧
        (j < compGmAt metaBase U w N s.mem (gmQIdx b) * slabSize N →
          p_cur = slabPtrOf N (compGmAt metaBase U w N s.mem) b (j / slabSize N))) :
    (Memory.spec 0).clientResult s
        (compOvfStepGenProg (((mkCompParams U V w N, (metaBase, itemBase)), (b, q_target)), acc)) =
      (Memory.spec 0).clientResult s_fix
        (ovfStepProg U V (ghostW w) N (epochHashSpace U (ghostW w) N) (((0, b), q_target), acc)) ∧
    (match acc with
      | ((((j, _), _), _), _) =>
        let res := (Memory.spec 0).clientResult s
          (compOvfStepGenProg (((mkCompParams U V w N, (metaBase, itemBase)), (b, q_target)), acc))
        match res with
        | ((((j_next, p_next), _), _), _) =>
          j_next = j + 1 ∧
          (j + 1 < compGmAt metaBase U w N s.mem (gmQIdx b) * slabSize N →
            p_next = slabPtrOf N (compGmAt metaBase U w N s.mem) b ((j + 1) / slabSize N))) := by
  rcases acc with ⟨⟨⟨⟨j, p_cur⟩, found⟩, j_found⟩, phys_found⟩
  obtain ⟨hj_bc, hp⟩ := hstep
  have hslot_fix : SlotStoreInv N
      (gmAt 0 U V (ghostW w) N (epochHashSpace U (ghostW w) N) s_fix.mem) := hcpl.gm_eq ▸ hslot
  have hj_bc_fix : j <
      bCount N (gmAt 0 U V (ghostW w) N (epochHashSpace U (ghostW w) N) s_fix.mem) b :=
    hcpl.gm_eq ▸ hj_bc
  have hp_fix : j < gmAt 0 U V (ghostW w) N (epochHashSpace U (ghostW w) N) s_fix.mem (gmQIdx b) *
      slabSize N →
      p_cur = slabPtrOf N (gmAt 0 U V (ghostW w) N (epochHashSpace U (ghostW w) N) s_fix.mem) b
        (j / slabSize N) := hcpl.gm_eq ▸ hp
  have hres_ovf_eq := clientResult_gmResolveOvfStepProg_congr
    (w₁ := w) (w₂ := ghostW w) (off₁ := offCompGM U w N)
    (off₂ := offGM U V (ghostW w) N (epochHashSpace U (ghostW w) N))
    (base₁ := metaBase) (base₂ := 0) (s₁ := s) (s₂ := s_fix)
    hcpl.gm_eq hb_pos hb hj_bc hslot hp
  obtain ⟨hphys_comp, hp_next⟩ := clientResult_gmResolveOvfStepProg
    (w := w) (off := offCompGM U w N) (base := metaBase) (b := b) (j := j) (p_cur := p_cur)
    s hb_pos hb hj_bc hslot hp
  rw [gmSliceAt_comp_eq] at hphys_comp hp_next
  obtain ⟨hovf_fix, _⟩ := clientResult_ovfStepProg
    (x := (((0, b), q_target), ((((j, p_cur), found), j_found), phys_found))) s_fix
    hb_pos hb hj_bc_fix hslot_fix hp_fix
  dsimp only [ovfQueryBase, ovfQueryBucket, ovfQueryQuot, ovfAccCursor,
    ovfAccSlotIdx, ovfAccFound, ovfAccMatchIdx, ovfAccPhys] at hovf_fix
  have hcomp_res :
      (Memory.spec 0).clientResult s
        (compOvfStepGenProg (((mkCompParams U V w N, (metaBase, itemBase)), (b, q_target)),
          ((((j, p_cur), found), j_found), phys_found))) =
      (Memory.spec 0).clientResult s_fix
        (ovfStepProg U V (ghostW w) N (epochHashSpace U (ghostW w) N)
          (((0, b), q_target), ((((j, p_cur), found), j_found), phys_found))) := by
    dsimp only [compOvfStepGenProg]
    simp only [pure_bind, cpToGmParams_mk]
    rw [prog_clientResult_bind, clientState_gmResolveOvfStepProg, hphys_comp,
      prog_clientResult_bind,
      clientResult_compReadPhysQuot_slotOf hcpl henv hslot hm_items hb hj_bc,
      clientState_compReadPhysQuotGenProg, hovf_fix, hres_ovf_eq]
    simp only [← hcpl.gm_eq]
    split_ifs <;> rfl
  refine ⟨hcomp_res, ?_⟩
  rw [hcomp_res, hovf_fix, ← hres_ovf_eq]
  dsimp only
  split_ifs <;> exact ⟨rfl, hp_next⟩

private theorem realizesBounded_compOvfStepGen :
    RealizesBounded .exact compOvfStepGenProg
      (((WordEncoding.encode (α := CompOvfCtx)).prodMap
        (WordEncoding.encode (α := CompOvfAcc))).trans (Fin.appendEquiv _ _).toEmbedding)
      (WordEncoding.encode (α := CompOvfAcc))
      CompOvfStepPre (fun _ _ => 0) :=
  (((Wire.realizesBounded ((((wireCpToGmParams.comp
      (Wire.id (ε := CompOvfCtx × CompOvfAcc) |>.projFst |>.projFst |>.projFst))
    |>.prod Wire.id.projFst.projFst.projSnd.projFst).prod
      Wire.id.projFst.projSnd.projFst).prod Wire.id.projSnd.projFst.projFst.projFst)
    realizesBounded_gmResolveOvfStep).bind₀
    ((Wire.realizesBounded (Wire.id.projFst.projFst.projFst.prod Wire.id.projSnd.projFst)
      realizesBounded_compReadPhysQuotGen).bind₀
      (rb_bindAdd1 Wire.id.projFst.projFst.projSnd.projFst.projFst.projFst.projFst
        (Wire.bindConstBounded 0 (Wire.branchEqBounded
          Wire.id.projFst.projFst.projFst.projFst.projSnd.projFst.projFst.projSnd Wire.id.projSnd
          (Wire.branchEqBounded Wire.id.projFst.projFst.projSnd
            Wire.id.projFst.projFst.projFst.projFst.projFst.projSnd.projSnd
            (Wire.bindConstBounded 1 (Wire.pureBounded ((((Wire.id.projFst.projFst.projSnd.prod
              Wire.id.projFst.projFst.projFst.projFst.projSnd.projSnd).prod Wire.id.projSnd).prod
              (Wire.id.projFst.projFst.projFst.projFst.projFst.projSnd.projFst.projFst.projFst
                |>.projFst)).prod Wire.id.projFst.projFst.projFst.projFst.projSnd.projFst)))
            (Wire.pureBounded ((((Wire.id.projFst.projSnd.prod
              Wire.id.projFst.projFst.projFst.projSnd.projSnd).prod Wire.id.projSnd).prod
              Wire.id.projFst.projFst.projFst.projFst.projSnd.projFst.projSnd).prod
                Wire.id.projFst.projFst.projFst.projFst.projSnd.projSnd)))
          (Wire.pureBounded ((((Wire.id.projFst.projSnd.prod
            Wire.id.projFst.projFst.projFst.projSnd.projSnd).prod
            Wire.id.projFst.projFst.projFst.projFst.projSnd.projFst.projFst.projSnd).prod
            Wire.id.projFst.projFst.projFst.projFst.projSnd.projFst.projSnd).prod
              Wire.id.projFst.projFst.projFst.projFst.projSnd.projSnd))))))).congr fun _ =>
              rfl).consequence
    (fun w d s _ hmem h => by
      rcases d with ⟨⟨⟨cp, ⟨metaBase, itemBase⟩⟩, ⟨b, q_target⟩⟩,
        ⟨⟨⟨⟨j, p_cur⟩, found⟩, j_found⟩, phys_found⟩⟩
      obtain ⟨U, V, N, m_items, s_fix, rfl, henv, hcpl, hslot, hm_items,
        hb_pos, hb, hj_bc, hp⟩ := h
      have hfit_meta : Fits w (metaBase + offCompItems U w N) :=
        lt_of_le_of_lt henv.meta_le_frontier hmem.frontier_fits
      have hphys_comp := compResolveOvfStep_slotOf (U := U) hb_pos hb hj_bc hslot hp
      have hbc_le : bCount N (compGmAt metaBase U w N s.mem) b ≤ N := bCount_le_n_max hslot b
      have hNU := henv.le_U
      refine ⟨?_, ?_,
        lt_of_le_of_lt ((Nat.succ_le_of_lt (hj_bc.trans_le hbc_le)).trans hNU) henv.lt_pow_U,
        Nat.two_pow_pos w, ?_⟩
      · simp only [cpToGmParams_mk]
        exact ⟨henv.toGmEnv hmem, hb_pos, hb, hj_bc, hslot, hp⟩
      · simp only [cpToGmParams_mk]
        rw [clientState_gmResolveOvfStepProg, hphys_comp]
        exact ⟨U, V, N, m_items, s_fix, b, j, rfl, henv, hcpl, hslot, hm_items, hb, hj_bc, rfl⟩
      · split_ifs
        exact ⟨fits_const_of_offCompItems hfit_meta (by decide), trivial⟩) (fun _ _ => le_rfl)

private theorem validProg_compOvfStepGen {w : ℕ} {x : CompOvfCtx × CompOvfAcc} {s : Memory.State}
    (h : CompOvfStepPre w x s) : ValidProg w 0 s (compOvfStepGenProg x) := by
  rcases x with ⟨⟨⟨cp, ⟨metaBase, itemBase⟩⟩, ⟨b, q_target⟩⟩,
    ⟨⟨⟨⟨j, p_cur⟩, found⟩, j_found⟩, phys_found⟩⟩
  obtain ⟨U, V, N, m_items, s_fix, rfl, henv, hcpl, hslot, hm_items,
    hb_pos, hb, hj_bc, hp⟩ := h
  have hphys_comp := compResolveOvfStep_slotOf (U := U) hb_pos hb hj_bc hslot hp
  dsimp only [compOvfStepGenProg]
  simp only [pure_bind, cpToGmParams_mk]
  valid_prog with [clientState_gmResolveOvfStepProg, hphys_comp]
  · exact (validProg_gmResolveOvfStep henv.pos_w hb_pos hb hj_bc hslot hp).of_frontier_le
      ((gmFrontier_comp_le U w N metaBase).trans henv.meta_le_frontier)
  · exact validProg_compReadPhysQuotGen
      ⟨U, V, N, m_items, s_fix, b, j, rfl, henv, hcpl, hslot, hm_items, hb, hj_bc, rfl⟩

/-- Wrapper for `iterate compOvfStepGenProg` matching `RealizesBounded.iterate₀`. -/
private def compOvfLoopGenProg (x : (CompOvfCtx × CompOvfAcc) × ℕ) : Memory.Prog CompOvfAcc :=
  iterate compOvfStepGenProg x.1.1 x.2 x.1.2

private theorem realizesBounded_compOvfLoopGen :
    RealizesBounded .exact compOvfLoopGenProg
      (WordEncoding.encode (α := (CompOvfCtx × CompOvfAcc) × ℕ))
      (WordEncoding.encode (α := CompOvfAcc))
      (fun w x s =>
        iterationSafe compOvfStepGenProg CompOvfStepPre w x.1.1 x.2 x.1.2 s)
      (fun _ _ => 0) :=
  RealizesBounded.iterate₀
    (WordEncoding.encode (α := CompOvfCtx))
    (WordEncoding.encode (α := CompOvfAcc))
    realizesBounded_compOvfStepGen
    memoryCost_compOvfStepGenProg_pos

private theorem iterate_compOvfStepGenProg_spec
    {metaBase itemBase U V w N m_items b q_target : ℕ} {s_fix s : Memory.State}
    (henv : CompEpochEnv U V w N metaBase itemBase m_items s)
    (hcpl : FixedCoupled metaBase itemBase U V w N s_fix s)
    (hslot : SlotStoreInv N (compGmAt metaBase U w N s.mem))
    (hm_items : epochTotalSlots N (compGmAt metaBase U w N s.mem) ≤ m_items)
    (hb_pos : 0 < bucketBits N) (hb : b < numBuckets N) :
    ∀ fuel j p_cur found j_found phys_found,
      j + fuel ≤ bCount N (compGmAt metaBase U w N s.mem) b →
      (j < compGmAt metaBase U w N s.mem (gmQIdx b) * slabSize N →
        p_cur = slabPtrOf N (compGmAt metaBase U w N s.mem) b (j / slabSize N)) →
      let ctx : CompOvfCtx := ((mkCompParams U V w N, (metaBase, itemBase)), (b, q_target))
      let acc : CompOvfAcc := ((((j, p_cur), found), j_found), phys_found)
      let prog := iterate compOvfStepGenProg ctx fuel acc
      let prog_fix := iterate (ovfStepProg U V (ghostW w) N (epochHashSpace U (ghostW w) N))
        ((0, b), q_target) fuel acc
      (Memory.spec 0).clientState s prog = s ∧
      (Memory.spec 0).clientResult s prog = (Memory.spec 0).clientResult s_fix prog_fix ∧
      memoryCost prog s ≤ 10 * fuel ∧
      iterationSafe compOvfStepGenProg CompOvfStepPre w ctx fuel acc s := by
  intro fuel
  induction fuel with
  | zero =>
    intro j p_cur found j_found phys_found _ _ ctx acc prog prog_fix
    exact ⟨rfl, rfl, by simp [prog, iterate], trivial⟩
  | succ fuel ih =>
    intro j p_cur found j_found phys_found hjf hp ctx acc prog prog_fix
    have hj_bc : j < bCount N (compGmAt metaBase U w N s.mem) b := by omega
    have hpre : CompOvfStepPre w (ctx, acc) s :=
      ⟨U, V, N, m_items, s_fix, rfl, henv, hcpl, hslot, hm_items, hb_pos, hb, hj_bc, hp⟩
    obtain ⟨hstep_eq, hstep_inv⟩ := clientResult_compOvfStepGenProg_eq
      (q_target := q_target) (acc := acc) henv hcpl hslot hm_items hb_pos hb ⟨hj_bc, hp⟩
    have hstep_st := clientState_compOvfStepGenProg (ctx, acc) s
    have hstep_st_fix := clientState_ovfStepProg U V (ghostW w) N (epochHashSpace U (ghostW w) N)
      (((0, b), q_target), acc) s_fix
    have hstep_cost := memoryCost_compOvfStepGenProg_le (ctx, acc) s
    set acc1 := (Memory.spec 0).clientResult s (compOvfStepGenProg (ctx, acc))
    rcases h1 : acc1 with ⟨⟨⟨⟨j_next, p_next⟩, found1⟩, j_found1⟩, phys_found1⟩
    dsimp only at hstep_inv
    rw [h1] at hstep_inv
    obtain ⟨rfl, hp_next⟩ := hstep_inv
    obtain ⟨hih_st, hih_res, hih_cost, hih_safe⟩ :=
      ih (j + 1) p_next found1 j_found1 phys_found1 (by omega) hp_next
    dsimp only [prog, prog_fix]
    unfold iterate
    rw [iterationSafe, StateTransitionSpec.clientState_bind, StateTransitionSpec.clientResult_bind,
      StateTransitionSpec.clientResult_bind,
      memoryCost_bind_of_clientState_eq hstep_st, hstep_st, hstep_st_fix, ← hstep_eq]
    change (Memory.spec 0).clientState s (iterate compOvfStepGenProg ctx fuel acc1) = s ∧
      (Memory.spec 0).clientResult s (iterate compOvfStepGenProg ctx fuel acc1) =
        (Memory.spec 0).clientResult s_fix
          (iterate (ovfStepProg U V (ghostW w) N (epochHashSpace U (ghostW w) N))
            ((0, b), q_target) fuel acc1) ∧
      memoryCost (compOvfStepGenProg (ctx, acc)) s +
        memoryCost (iterate compOvfStepGenProg ctx fuel acc1) s ≤ 10 * (fuel + 1) ∧
      CompOvfStepPre w (ctx, acc) s ∧
      iterationSafe compOvfStepGenProg CompOvfStepPre w ctx fuel acc1 s
    rw [h1]
    dsimp only [ctx, acc] at hstep_cost hih_st hih_res hih_cost hih_safe ⊢
    exact ⟨hih_st, hih_res, by omega, ⟨hpre, hih_safe⟩⟩

/-- Phase 2 overflow search on compacted metadata (`¬ReadsWidth`): scans overflow slots
`j ∈ [effBucketCap N, bCount N gm b)` in bucket `b` for `q_target`, returning
`((found, j_found), phys_found)`. -/
private def compSearchOverflowGenProg : CompOvfCtx → Memory.Prog ((ℕ × ℕ) × ℕ)
  | ((cp, (metaBase, itemBase)), (b, q_target)) => do
    let z0 ← pure 0
    if cpBucketBits cp = z0 then
      pure ((z0, z0), z0)
    else do
      let init ← gmInitOvfSearchProg ((cpToGmParams cp, metaBase), b)
      let res ← compOvfLoopGenProg
        ((((cp, (metaBase, itemBase)), (b, q_target)),
          ((((cpMinCap cp, init.1), z0), z0), z0)), init.2)
      pure ((res.1.1.2, res.1.2), res.2)

/-- Precondition for `compSearchOverflowGenProg`. -/
private def CompSearchOverflowPre (w : ℕ) : CompOvfCtx → Memory.State → Prop
  | ((cp, (metaBase, itemBase)), (b, _q_target)), s =>
    ∃ U V N m_items s_fix,
      cp = mkCompParams U V w N ∧
      CompEpochEnv U V w N metaBase itemBase m_items s ∧
      FixedCoupled metaBase itemBase U V w N s_fix s ∧
      SlotStoreInv N (compGmAt metaBase U w N s.mem) ∧
      epochTotalSlots N (compGmAt metaBase U w N s.mem) ≤ m_items ∧
      b < numBuckets N

private theorem compSearchOverflowGenProg_spec
    {metaBase itemBase U V w N m_items b q_target : ℕ} {s_fix s : Memory.State}
    (henv : CompEpochEnv U V w N metaBase itemBase m_items s)
    (hcpl : FixedCoupled metaBase itemBase U V w N s_fix s)
    (hslot : SlotStoreInv N (compGmAt metaBase U w N s.mem))
    (hm_items : epochTotalSlots N (compGmAt metaBase U w N s.mem) ≤ m_items)
    (hb : b < numBuckets N) :
    let gm := compGmAt metaBase U w N s.mem
    let prog := compSearchOverflowGenProg
      (((mkCompParams U V w N, (metaBase, itemBase)), (b, q_target)))
    let prog_fix := searchOverflowProg U V (ghostW w) N (epochHashSpace U (ghostW w) N)
      ((0, b), q_target)
    (Memory.spec 0).clientState s prog = s ∧
    (Memory.spec 0).clientResult s prog = (Memory.spec 0).clientResult s_fix prog_fix ∧
    memoryCost prog s ≤ 8 + 10 * (bCount N gm b - effBucketCap N) ∧
    (0 < bucketBits N →
      let init := (Memory.spec 0).clientResult s
        (gmInitOvfSearchProg ((mkGmParams w N (offCompGM U w N), metaBase), b))
      iterationSafe compOvfStepGenProg CompOvfStepPre w
        (((mkCompParams U V w N, (metaBase, itemBase)), (b, q_target)))
        init.2 ((((min N (effBucketCap N), init.1), 0), 0), 0) s) := by
  intro gm prog prog_fix
  rcases Nat.eq_zero_or_pos (bucketBits N) with hb0 | hb_pos
  · simp only [prog, prog_fix, compSearchOverflowGenProg, cpBucketBits_mk, searchOverflowProg,
      searchOverflowGenProg, p_bucketBits_mk, hb0, ↓reduceIte, pure_bind]
    exact ⟨rfl, rfl, by simp, fun h => by omega⟩
  · have hb_ne : bucketBits N ≠ 0 := hb_pos.ne'
    have hinit_eq := clientResult_gmInitOvfSearchProg_congr
      (w₁ := w) (w₂ := ghostW w) (off₁ := offCompGM U w N)
      (off₂ := offGM U V (ghostW w) N (epochHashSpace U (ghostW w) N))
      (base₁ := metaBase) (base₂ := 0) (s₁ := s) (s₂ := s_fix)
      hcpl.gm_eq hb_pos hb hslot
    have hinit_fix := clientResult_gmInitOvfSearchProg
      (w := w) (off := offCompGM U w N) (base := metaBase) (b := b) s hb_pos hb hslot
    rw [gmSliceAt_comp_eq] at hinit_fix
    have hcost_init := memoryCost_gmInitOvfSearchProg_le
      ((mkGmParams w N (offCompGM U w N), metaBase), b) s
    set init := (Memory.spec 0).clientResult s
      (gmInitOvfSearchProg ((mkGmParams w N (offCompGM U w N), metaBase), b)) with hinit
    have hbc_le : bCount N gm b ≤ N := bCount_le_n_max hslot b
    have hprog : prog = (do
        let a ← gmInitOvfSearchProg ((mkGmParams w N (offCompGM U w N), metaBase), b)
        let res ← iterate compOvfStepGenProg
          ((mkCompParams U V w N, (metaBase, itemBase)), (b, q_target))
          a.2 ((((min N (effBucketCap N), a.1), 0), 0), 0)
        pure ((res.1.1.2, res.1.2), res.2)) := by
      dsimp only [prog, compSearchOverflowGenProg, compOvfLoopGenProg, succinct_param_simps]
      simp only [pure_bind, hb_ne, ↓reduceIte]
    have hprog_fix_res : (Memory.spec 0).clientResult s_fix prog_fix =
        (Memory.spec 0).clientResult s_fix
          (do
            let res ← iterate (ovfStepProg U V (ghostW w) N (epochHashSpace U (ghostW w) N))
              ((0, b), q_target) init.2 ((((min N (effBucketCap N), init.1), 0), 0), 0)
            pure ((res.1.1.2, res.1.2), res.2)) := by
      simp only [prog_fix, searchOverflowProg, searchOverflowGenProg, succinct_param_simps, hb_ne,
        ↓reduceIte, ovfSearchBase, ovfSearchBucket, ovfLoopGenProg_mk, ovfLoopProg, pure_bind]
      rw [clientResult_bind, clientState_gmInitOvfSearchProg, ← hinit_eq]
    rw [hprog, clientState_bind, clientResult_bind,
      memoryCost_bind_of_clientState_eq (clientState_gmInitOvfSearchProg _ s),
      clientState_gmInitOvfSearchProg, hprog_fix_res, ← hinit]
    dsimp only [gm] at hbc_le ⊢
    by_cases hovf : effBucketCap N < bCount N (compGmAt metaBase U w N s.mem) b
    · have hmin_eq : min N (effBucketCap N) = effBucketCap N := by omega
      have hjf : effBucketCap N + init.2 ≤ bCount N (compGmAt metaBase U w N s.mem) b := by
        rw [hinit_fix.1]; omega
      obtain ⟨hl_st, hl_res, hl_cost, hl_safe⟩ := iterate_compOvfStepGenProg_spec
        (q_target := q_target) henv hcpl hslot hm_items hb_pos hb
        init.2 (effBucketCap N) init.1 0 0 0 hjf (hinit_fix.2 hovf)
      rw [hmin_eq, clientState_bind, hl_st, clientResult_bind, hl_st, clientResult_bind,
        clientState_iterate_eq_of_step _ _ _ _ _ (fun x t => clientState_ovfStepProg _ _ _ _ _ x t),
        memoryCost_bind_of_clientState_eq hl_st, hl_res, clientState_pure, clientResult_pure,
        clientResult_pure, memoryCost_pure, ← hinit_fix.1]
      exact ⟨rfl, rfl, by omega, fun _ => hl_safe⟩
    · have hfuel0 : init.2 = 0 := by rw [hinit_fix.1]; omega
      rw [hfuel0]
      dsimp only [iterate]
      rw [pure_bind, clientState_pure, clientResult_pure, clientResult_pure, memoryCost_pure]
      exact ⟨rfl, rfl, by omega, fun _ => trivial⟩
where
  clientState_iterate_eq_of_step {δ σ : Type} (body : δ × σ → Memory.Prog σ)
      (ctx : δ) (fuel : ℕ) (acc : σ) (st : Memory.State)
      (hbody : ∀ x t, (Memory.spec 0).clientState t (body x) = t) :
      (Memory.spec 0).clientState st (iterate body ctx fuel acc) = st := by
    induction fuel generalizing acc with
    | zero => rfl
    | succ fuel ih =>
      unfold iterate
      rw [clientState_bind, hbody, ih]

private theorem realizesBounded_compSearchOverflowGen :
    RealizesBounded .exact compSearchOverflowGenProg
      (WordEncoding.encode (α := CompOvfCtx))
      (WordEncoding.encode (α := (ℕ × ℕ) × ℕ))
      CompSearchOverflowPre (fun _ _ => 0) :=
  ((Wire.bindConstBounded 0 (Wire.branchEqBounded (Wire.id.projFst.projFst.projFst.wordAt ⟨20, by
    decide⟩) Wire.id.projSnd
    (Wire.pureBounded ((Wire.id.projSnd.prod Wire.id.projSnd).prod Wire.id.projSnd))
    ((Wire.realizesBounded (((wireCpToGmParams.comp Wire.id.projFst.projFst.projFst).prod
      Wire.id.projFst.projFst.projSnd.projFst).prod Wire.id.projFst.projSnd.projFst)
      realizesBounded_gmInitOvfSearch).bind₀
      ((Wire.realizesBounded ((Wire.id.projFst.projFst.prod
        ((((Wire.id.projFst.projFst.projFst.projFst.wordAt ⟨33, by decide⟩ |>.prod
        Wire.id.projSnd.projFst).prod
          Wire.id.projFst.projSnd).prod Wire.id.projFst.projSnd).prod Wire.id.projFst.projSnd)).prod
            Wire.id.projSnd.projSnd)
        realizesBounded_compOvfLoopGen).bind₀
        (Wire.pureBounded ((Wire.id.projSnd.projFst.projFst.projSnd.prod
          Wire.id.projSnd.projFst.projSnd).prod Wire.id.projSnd.projSnd)))))).congr
    fun _ => rfl).consequence (fun w ⟨⟨_, ⟨metaBase, itemBase⟩⟩, ⟨b, q_target⟩⟩ s _ hmem h => by
      obtain ⟨U, V, N, m_items, s_fix, rfl, henv, hcpl, hslot, hm_items, hb⟩ := h
      refine ⟨Nat.two_pow_pos w, ?_⟩
      split_ifs with hz
      change cpBucketBits (mkCompParams U V w N) ≠ 0 at hz
      rw [cpBucketBits_mk] at hz
      have hb_pos := Nat.pos_of_ne_zero hz
      refine ⟨?_, ?_, trivial⟩
      · simp only [cpToGmParams_mk]
        exact ⟨henv.toGmEnv hmem, hb_pos, hb, hslot⟩
      · rw [clientState_gmInitOvfSearchProg]
        dsimp only [cpMinCap_mk, cpToGmParams_mk]
        exact (compSearchOverflowGenProg_spec (q_target := q_target)
          henv hcpl hslot hm_items hb).2.2.2 hb_pos) (fun _ _ => le_rfl)

private theorem validProg_compSearchOverflowGen {w : ℕ} {d : CompOvfCtx} {s : Memory.State}
    (h : CompSearchOverflowPre w d s) : ValidProg w 0 s (compSearchOverflowGenProg d) := by
  rcases d with ⟨⟨cp, ⟨metaBase, itemBase⟩⟩, ⟨b, q_target⟩⟩
  obtain ⟨U, V, N, m_items, s_fix, rfl, henv, hcpl, hslot, hm_items, hb⟩ := h
  have hspec := compSearchOverflowGenProg_spec (q_target := q_target) henv hcpl hslot hm_items hb
  dsimp only [compSearchOverflowGenProg, compOvfLoopGenProg, succinct_param_simps]
  simp only [pure_bind]
  valid_prog with [clientState_gmInitOvfSearchProg]
  · rename_i hb0
    exact (validProg_gmInitOvfSearch henv.pos_w (Nat.pos_of_ne_zero hb0) hb hslot).of_frontier_le
      ((gmFrontier_comp_le U w N metaBase).trans henv.meta_le_frontier)
  · rename_i hb0
    exact validProg_iterate _ _ s (fun _ _ hpre => validProg_compOvfStepGen hpre)
      (hspec.2.2.2 (Nat.pos_of_ne_zero hb0))

/-! ## Section 4: Combined Bucket Search (`compSearchBucketGenProg`) and Lookup
(`compQueryBodyGenProg`) -/

/-- Combined two-phase bucket search on compacted metadata (`¬ReadsWidth`):
searches micro-chain `(b, m)` via `compSearchMicroChainGenProg`, and on miss searches overflow
slots via `compSearchOverflowGenProg`. Returns `((found, j_found), phys_found)`. -/
def compSearchBucketGenProg :
    ((CompParams × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ → Memory.Prog ((ℕ × ℕ) × ℕ)
  | (((cp, (metaBase, itemBase)), (b, q_target)), m) => do
    let (((_, found1), j_found), phys_found) ← compSearchMicroChainGenProg
      ((((cp, (metaBase, itemBase)), (b, q_target)), m))
    let z1 ← pure 1
    if found1 = z1 then
      pure ((found1, j_found), phys_found)
    else
      compSearchOverflowGenProg (((cp, (metaBase, itemBase)), (b, q_target)))

open Classical in
private theorem fixedCoupled_search_fix_specs
    {metaBase itemBase U V w N b q_target m : ℕ} {L : List ℕ} {s_fix s : Memory.State}
    (hw : 0 < w) (hnU : N ≤ U) (hU : U < 2 ^ w) (hV : V ≤ 2 ^ w)
    (hcpl : FixedCoupled metaBase itemBase U V w N s_fix s)
    (hslot : SlotStoreInv N (compGmAt metaBase U w N s.mem))
    (hb : b < numBuckets N) (hm : m < numMicroPerBucket N)
    (hchain : IsDLChain N (lmHead N (compLmAt metaBase U w N s.mem) b m)
      (lmPrev N (compLmAt metaBase U w N s.mem) b)
      (lmNext N (compLmAt metaBase U w N s.mem) b) L)
    (hc_lt : ∀ j ∈ L, j < bCount N (compGmAt metaBase U w N s.mem) b) :
    (Memory.spec 0).clientState s_fix
        (searchMicroChainProg U V (ghostW w) N (epochHashSpace U (ghostW w) N)
          (((0, b), q_target), m)) = s_fix ∧
    (Memory.spec 0).clientState s_fix
        (searchBucketProg U V (ghostW w) N (epochHashSpace U (ghostW w) N)
          (((0, b), q_target), m)) = s_fix ∧
    (match (Memory.spec 0).clientResult s_fix
      (searchBucketProg U V (ghostW w) N (epochHashSpace U (ghostW w) N)
        (((0, b), q_target), m))
    with
    | ((found, j_found), phys_found) =>
      found = 1 →
        j_found < bCount N (compGmAt metaBase U w N s.mem) b ∧
        phys_found = slotOf N (compGmAt metaBase U w N s.mem) b j_found) := by
  have hslot_fix := hcpl.gm_eq ▸ hslot
  have hchain_fix := hcpl.lm_eq ▸ hchain
  have hc_lt_fix := hcpl.gm_eq ▸ hc_lt
  have hghost := ghostDictEnvGen hw hnU hU hV
  have hsb := searchBucketProg_spec (h_space := epochHashSpace U (ghostW w) N)
    (d := (((0, b), q_target), m)) hghost hb hm hslot_fix hchain_fix hc_lt_fix
  refine ⟨(searchMicroChainProg_spec (d := (((0, b), q_target), m))
      hghost hb hm hslot_fix hchain_fix hc_lt_fix).1, hsb.1, ?_⟩
  have hres_spec := hsb.2.2
  dsimp only [ovfQueryBase, ovfQueryBucket, ovfQueryQuot] at hres_spec
  rcases hres_eq : (Memory.spec 0).clientResult s_fix
      (searchBucketProg U V (ghostW w) N (epochHashSpace U (ghostW w) N)
        (((0, b), q_target), m)) with ⟨⟨found, j_found⟩, phys_found⟩
  rw [hres_eq] at hres_spec
  dsimp only [ovfSearchFound, ovfSearchIdx] at hres_spec ⊢
  intro hf1
  split_ifs at hres_spec with hex
  · obtain ⟨_, hj_bc_fix, _, _, hphys_eq⟩ := hres_spec
    exact ⟨hcpl.gm_eq.symm ▸ hj_bc_fix, hcpl.gm_eq.symm ▸ hphys_eq⟩
  · omega

theorem compSearchBucketGenProg_spec
    {metaBase itemBase U V w N m_items b q_target m : ℕ} {L : List ℕ} {s_fix s : Memory.State}
    (henv : CompEpochEnv U V w N metaBase itemBase m_items s)
    (hcpl : FixedCoupled metaBase itemBase U V w N s_fix s)
    (hslot : SlotStoreInv N (compGmAt metaBase U w N s.mem))
    (hm_items : epochTotalSlots N (compGmAt metaBase U w N s.mem) ≤ m_items)
    (hb : b < numBuckets N) (hm : m < numMicroPerBucket N)
    (hchain : IsDLChain N (lmHead N (compLmAt metaBase U w N s.mem) b m)
      (lmPrev N (compLmAt metaBase U w N s.mem) b)
      (lmNext N (compLmAt metaBase U w N s.mem) b) L)
    (hc_lt : ∀ j ∈ L, j < bCount N (compGmAt metaBase U w N s.mem) b) :
    let gm := compGmAt metaBase U w N s.mem
    let prog := compSearchBucketGenProg
      ((((mkCompParams U V w N, (metaBase, itemBase)), (b, q_target)), m))
    let prog_fix := searchBucketProg U V (ghostW w) N (epochHashSpace U (ghostW w) N)
      (((0, b), q_target), m)
    (Memory.spec 0).clientState s prog = s ∧
    (Memory.spec 0).clientResult s prog = (Memory.spec 0).clientResult s_fix prog_fix ∧
    memoryCost prog s ≤ 10 + 12 * L.length + 10 * (bCount N gm b - effBucketCap N) := by
  intro gm prog prog_fix
  obtain ⟨hst1, hres1, hcost1, _⟩ := compSearchMicroChainGenProg_spec
    (q_target := q_target) henv hcpl hslot hm_items hb hm hchain hc_lt
  obtain ⟨hst2, hres2, hcost2, _⟩ := compSearchOverflowGenProg_spec
    (q_target := q_target) henv hcpl hslot hm_items hb
  have hst1_fix :=
    (fixedCoupled_search_fix_specs (q_target := q_target)
      henv.pos_w henv.le_U henv.lt_pow_U henv.le_pow_V hcpl hslot hb hm hchain hc_lt).1
  rcases hres_fix : (Memory.spec 0).clientResult s_fix
      (searchMicroChainProg U V (ghostW w) N (epochHashSpace U (ghostW w) N)
        (((0, b), q_target), m)) with ⟨⟨⟨ptr1, found1⟩, j1⟩, phys1⟩
  rw [hres_fix] at hres1
  have hfix_eq : (Memory.spec 0).clientResult s_fix prog_fix =
      (Memory.spec 0).clientResult s_fix
        (if found1 = 1 then pure ((1, j1), phys1)
        else searchOverflowProg U V (ghostW w) N (epochHashSpace U (ghostW w) N)
          ((0, b), q_target)) := by
    simp only [prog_fix, searchBucketProg, searchBucketGenProg, searchBucketGenQuery,
      searchMicroChainGenProg_mk, searchOverflowGenProg_mk, pure_bind]
    rw [StateTransitionSpec.clientResult_bind, hst1_fix, hres_fix]
  rw [hfix_eq]
  dsimp only [prog, compSearchBucketGenProg]
  simp only [pure_bind]
  rw [clientState_bind, hst1, hres1, clientResult_bind, hst1, hres1,
    memoryCost_bind_of_clientState_eq hst1, hres1]
  dsimp only [gm]
  split_ifs with hf1
  · subst hf1
    rw [clientState_pure, clientResult_pure, clientResult_pure, memoryCost_pure]
    exact ⟨rfl, rfl, by omega⟩
  · exact ⟨hst2, hres2, by omega⟩

theorem realizesBounded_compSearchBucketGen :
    RealizesBounded .exact compSearchBucketGenProg
      (WordEncoding.encode (α := ((CompParams × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ))
      (WordEncoding.encode (α := (ℕ × ℕ) × ℕ))
      CompSearchBucketPre (fun _ _ => 0) :=
  ((realizesBounded_compSearchMicroChainGen.bind₀
    (Wire.bindConstBounded 1 (Wire.branchEqBounded Wire.id.projFst.projSnd.projFst.projFst.projSnd
      Wire.id.projSnd
      (Wire.pureBounded ((Wire.id.projFst.projSnd.projFst.projFst.projSnd.prod
        Wire.id.projFst.projSnd.projFst.projSnd).prod Wire.id.projFst.projSnd.projSnd))
      (Wire.realizesBounded Wire.id.projFst.projFst.projFst
        realizesBounded_compSearchOverflowGen)))).congr
    fun _ => rfl).consequence (fun w d s _ hmem h => by
      rcases d with ⟨⟨⟨_, ⟨metaBase, itemBase⟩⟩, ⟨b, q_target⟩⟩, m⟩
      obtain ⟨U, V, N, m_items, s_fix, L, rfl, henv, hcpl, hslot, hm_items,
        hb, hm_lt, hchain, hc_lt⟩ := h
      have hfit_meta : Fits w (metaBase + offCompItems U w N) :=
        lt_of_le_of_lt henv.meta_le_frontier hmem.frontier_fits
      have hst1 := (compSearchMicroChainGenProg_spec (q_target := q_target)
        henv hcpl hslot hm_items hb hm_lt hchain hc_lt).1
      refine ⟨⟨U, V, N, m_items, s_fix, L, rfl, henv, hcpl, hslot, hm_items,
          hb, hm_lt, hchain, hc_lt⟩,
        fits_const_of_offCompItems hfit_meta (by decide), ?_⟩
      split_ifs
      rw [hst1]
      exact ⟨U, V, N, m_items, s_fix, rfl, henv, hcpl, hslot, hm_items, hb⟩) (fun _ _ => le_rfl)

theorem validProg_compSearchBucketGen {w : ℕ}
    {d : ((CompParams × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ} {s : Memory.State}
    (h : CompSearchBucketPre w d s) : ValidProg w 0 s (compSearchBucketGenProg d) := by
  rcases d with ⟨⟨⟨_, metaBase, itemBase⟩, ⟨b, q_target⟩⟩, m⟩
  obtain ⟨U, V, N, m_items, s_fix, L, rfl, henv, hcpl, hslot, hm_items,
    hb, hm_lt, hchain, hc_lt⟩ := h
  have hst1 := (compSearchMicroChainGenProg_spec (q_target := q_target)
    henv hcpl hslot hm_items hb hm_lt hchain hc_lt).1
  dsimp only [compSearchBucketGenProg]; simp only [pure_bind]
  refine validProg_bind (validProg_compSearchMicroChainGen
    ⟨U, V, N, m_items, s_fix, L, rfl, henv, hcpl, hslot, hm_items, hb, hm_lt, hchain, hc_lt⟩) ?_
  rw [hst1]
  exact validProg_ite (fun _ => validProg_pure _)
    (fun _ => validProg_compSearchOverflowGen
      ⟨U, V, N, m_items, s_fix, rfl, henv, hcpl, hslot, hm_items, hb⟩)

/-- Compacted dictionary lookup body (`¬ReadsWidth`):
searches bucket `(b, m)` for `q_target`, and if found (`found = 1`), translates `phys` via
`denseOfPhysGenProg` and reads `some v` from the dense item stream. -/
def compQueryBodyGenProg :
    ((CompParams × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ → Memory.Prog (Option ℕ)
  | (((cp, (metaBase, itemBase)), (b, q_target)), m) => do
    let ((found, _), phys) ← compSearchBucketGenProg
      ((((cp, (metaBase, itemBase)), (b, q_target)), m))
    let z1 ← pure 1
    if found = z1 then do
      let v ← compReadPhysValGenProg ((cp, (metaBase, itemBase)), phys)
      pure (some v)
    else
      pure none

open Classical in
theorem searchBucket_found_slotOf
    {metaBase itemBase U V w N m_items b q_target m : ℕ} {L : List ℕ} {s_fix s : Memory.State}
    (henv : CompEpochEnv U V w N metaBase itemBase m_items s)
    (hcpl : FixedCoupled metaBase itemBase U V w N s_fix s)
    (hslot : SlotStoreInv N (compGmAt metaBase U w N s.mem))
    (hm_items : epochTotalSlots N (compGmAt metaBase U w N s.mem) ≤ m_items)
    (hb : b < numBuckets N) (hm : m < numMicroPerBucket N)
    (hchain : IsDLChain N (lmHead N (compLmAt metaBase U w N s.mem) b m)
      (lmPrev N (compLmAt metaBase U w N s.mem) b)
      (lmNext N (compLmAt metaBase U w N s.mem) b) L)
    (hc_lt : ∀ j ∈ L, j < bCount N (compGmAt metaBase U w N s.mem) b) :
    match (Memory.spec 0).clientResult s
      (compSearchBucketGenProg ((((mkCompParams U V w N, (metaBase, itemBase)), (b, q_target)), m)))
    with
    | ((found, j_found), phys_found) =>
      found = 1 →
        j_found < bCount N (compGmAt metaBase U w N s.mem) b ∧
        phys_found = slotOf N (compGmAt metaBase U w N s.mem) b j_found := by
  have hres_sb := (compSearchBucketGenProg_spec (q_target := q_target)
    henv hcpl hslot hm_items hb hm hchain hc_lt).2.1
  rw [hres_sb]
  exact (fixedCoupled_search_fix_specs (q_target := q_target)
    henv.pos_w henv.le_U henv.lt_pow_U henv.le_pow_V hcpl hslot hb hm hchain hc_lt).2.2

open Classical in
theorem compQueryBodyGenProg_spec
    {metaBase itemBase U V w N m_items b q_target m : ℕ} {L : List ℕ} {s_fix s : Memory.State}
    (henv : CompEpochEnv U V w N metaBase itemBase m_items s)
    (hcpl : FixedCoupled metaBase itemBase U V w N s_fix s)
    (hslot : SlotStoreInv N (compGmAt metaBase U w N s.mem))
    (hm_items : epochTotalSlots N (compGmAt metaBase U w N s.mem) ≤ m_items)
    (hb : b < numBuckets N) (hm : m < numMicroPerBucket N)
    (hchain : IsDLChain N (lmHead N (compLmAt metaBase U w N s.mem) b m)
      (lmPrev N (compLmAt metaBase U w N s.mem) b)
      (lmNext N (compLmAt metaBase U w N s.mem) b) L)
    (hc_lt : ∀ j ∈ L, j < bCount N (compGmAt metaBase U w N s.mem) b) :
    let gm := compGmAt metaBase U w N s.mem
    let prog := compQueryBodyGenProg
      ((((mkCompParams U V w N, (metaBase, itemBase)), (b, q_target)), m))
    let prog_fix := queryBodyProg U V (ghostW w) N (epochHashSpace U (ghostW w) N)
      (((0, b), q_target), m)
    (Memory.spec 0).clientState s prog = s ∧
    (Memory.spec 0).clientResult s prog = (Memory.spec 0).clientResult s_fix prog_fix ∧
    memoryCost prog s ≤ 16 + 12 * L.length + 10 * (bCount N gm b - effBucketCap N) := by
  intro gm prog prog_fix
  obtain ⟨hst_sb, hres_sb, hcost_sb⟩ := compSearchBucketGenProg_spec
    (q_target := q_target) henv hcpl hslot hm_items hb hm hchain hc_lt
  obtain ⟨_, hst_sb_fix, hfnd⟩ := fixedCoupled_search_fix_specs (q_target := q_target)
    henv.pos_w henv.le_U henv.lt_pow_U henv.le_pow_V hcpl hslot hb hm hchain hc_lt
  dsimp only [prog, prog_fix, compQueryBodyGenProg]
  simp only [queryBodyProg, queryBodyGenProg, searchBucketGenProg_mk, readValGenProg_mk, pure_bind]
  rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientResult_bind,
    StateTransitionSpec.clientResult_bind, memoryCost_bind_of_clientState_eq hst_sb,
    hst_sb, hst_sb_fix]
  rcases hres_eq : (Memory.spec 0).clientResult s
      (compSearchBucketGenProg
        ((((mkCompParams U V w N, (metaBase, itemBase)), (b, q_target)), m))) with
    ⟨⟨found, j_found⟩, phys_found⟩
  rw [hres_eq] at hres_sb
  rw [← hres_sb] at hfnd ⊢
  dsimp only [ovfSearchFound, ovfQueryBase] at hfnd ⊢
  dsimp only [gm]
  split_ifs with hf1
  · obtain ⟨hj_bc, hphys_comp⟩ := hfnd hf1
    have hphys_lt : phys_found < N := by
      rw [hphys_comp]; exact (slotOf_lt_and_injective hslot).1 b hb j_found hj_bc
    have hrv_cost := memoryCost_compReadPhysValGenProg_le
      ((mkCompParams U V w N, (metaBase, itemBase)), phys_found) s
    rw [clientState_bind, clientState_compReadPhysValGenProg, clientState_pure,
      clientResult_bind, clientState_compReadPhysValGenProg, clientResult_pure,
      clientResult_bind, clientState_readValProg,
      clientResult_readValProg s_fix hphys_lt, clientResult_pure,
      memoryCost_bind_of_clientState_eq (clientState_compReadPhysValGenProg _ s), memoryCost_pure,
      hphys_comp, clientResult_compReadPhysVal_slotOf hcpl henv hslot hm_items hb hj_bc]
    rw [hphys_comp] at hrv_cost
    exact ⟨rfl, rfl, by omega⟩
  · simp only [memoryCost_pure]
    exact ⟨rfl, rfl, by omega⟩

/-- Under `CompSearchBucketPre w d s`, `1` fits in a `w`-bit word. -/
theorem CompSearchBucketPre.fits_one {w : ℕ}
    {d : ((CompParams × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ} {s : Memory.State}
    (h : CompSearchBucketPre w d s) : Fits w 1 := by
  rcases d with ⟨⟨⟨cp, ⟨metaBase, itemBase⟩⟩, ⟨b, q_target⟩⟩, m⟩
  obtain ⟨U, V, N, _, _, _, rfl, henv, _⟩ := h
  exact Cslib.WordRAM.fits_one henv.pos_w.ne'

/-- Under `CompSearchBucketPre w (((cp, (metaBase, itemBase)), (b, q_target)), m) s`,
`compSearchBucketGenProg` preserves `s`, and when the found flag is `1` its result yields a valid
physical slot `slotOf N gm b j_found`. -/
theorem CompSearchBucketPre.found_slotOf {w : ℕ}
    {cp : CompParams} {metaBase itemBase b q_target m : ℕ} {s : Memory.State}
    (h : CompSearchBucketPre w (((cp, (metaBase, itemBase)), (b, q_target)), m) s) :
    let prog := compSearchBucketGenProg (((cp, (metaBase, itemBase)), (b, q_target)), m)
    (Memory.spec 0).clientState s prog = s ∧
    ∀ {found j_found phys_found : ℕ},
      (Memory.spec 0).clientResult s prog = ((found, j_found), phys_found) →
      found = 1 →
        ∃ U V N m_items s_fix,
          cp = mkCompParams U V w N ∧
          CompEpochEnv U V w N metaBase itemBase m_items s ∧
          FixedCoupled metaBase itemBase U V w N s_fix s ∧
          SlotStoreInv N (compGmAt metaBase U w N s.mem) ∧
          totalSlots N (compGmAt metaBase U w N s.mem) ≤ m_items ∧
          b < numBuckets N ∧
          j_found < bCount N (compGmAt metaBase U w N s.mem) b ∧
          phys_found = slotOf N (compGmAt metaBase U w N s.mem) b j_found := by
  obtain ⟨U, V, N, m_items, s_fix, L, rfl, henv, hcpl, hslot, hm_items,
    hb, hm_lt, hchain, hc_lt⟩ := h
  refine ⟨(compSearchBucketGenProg_spec (q_target := q_target)
      henv hcpl hslot hm_items hb hm_lt hchain hc_lt).1, fun hres hfound => ?_⟩
  have hfnd := searchBucket_found_slotOf (q_target := q_target)
    henv hcpl hslot hm_items hb hm_lt hchain hc_lt
  rw [hres] at hfnd
  obtain ⟨hj_bc, hphys⟩ := hfnd hfound
  exact ⟨U, V, N, m_items, s_fix, rfl, henv, hcpl, hslot, hm_items, hb, hj_bc, hphys⟩

theorem realizesBounded_compQueryBodyGen :
    RealizesBounded .exact compQueryBodyGenProg
      (WordEncoding.encode (α := ((CompParams × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ))
      (WordEncoding.encode (α := Option ℕ))
      CompSearchBucketPre (fun _ _ => 0) :=
  ((realizesBounded_compSearchBucketGen.bind₀
    (Wire.bindConstBounded 1 (Wire.branchEqBounded Wire.id.projFst.projSnd.projFst.projFst
      Wire.id.projSnd
      ((Wire.realizesBounded (Wire.id.projFst.projFst.projFst.projFst.prod
        Wire.id.projFst.projSnd.projSnd) realizesBounded_compReadPhysValGen).bind₀
        (Wire.pureSomeBounded Wire.id.projSnd))
      Wire.pureNoneBounded))).congr fun _ => rfl).consequence (fun _ d s _ _ h => by
      refine ⟨h, h.fits_one, ?_⟩
      split_ifs with hc
      obtain ⟨hst_b, hfnd⟩ := h.found_slotOf
      refine ⟨?_, h.fits_one⟩
      rw [hst_b]
      obtain ⟨U, V, N, m_items, s_fix, hcp, henv, hcpl, hslot, hm_items, hb, hj_bc, hphys⟩ :=
        hfnd rfl hc
      exact ⟨U, V, N, m_items, s_fix, d.1.2.1, _, hcp, henv, hcpl, hslot, hm_items, hb, hj_bc,
        hphys⟩) (fun _ _ => le_rfl)

theorem validProg_compQueryBodyGen {w : ℕ}
    {d : ((CompParams × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ} {s : Memory.State}
    (h : CompSearchBucketPre w d s) : ValidProg w 0 s (compQueryBodyGenProg d) := by
  obtain ⟨hst_sb, hfnd⟩ := h.found_slotOf
  dsimp only [compQueryBodyGenProg]
  simp only [pure_bind]
  valid_prog [validProg_compSearchBucketGen h] with [hst_sb]
  rename_i hc
  obtain ⟨U, V, N, m_items, s_fix, hcp, henv, hcpl, hslot, hm_items, hb, hj_bc, hphys⟩ :=
    hfnd rfl hc
  exact validProg_compReadPhysValGen
    ⟨U, V, N, m_items, s_fix, d.1.2.1, _, hcp, henv, hcpl, hslot, hm_items, hb, hj_bc, hphys⟩

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct
