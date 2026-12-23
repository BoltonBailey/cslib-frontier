/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CopyStageDataPolyTime
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.StageDataPolyTime
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipeCompose
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipeRekey
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.EncLen

/-!
# Encoding length of local recipes

`LocalRecipe.Small` bounds the numeric fields, source indices, list lengths and
encoded tables by a common parameter. Each layer of list framing costs one
additional degree. `length_eLocalRecipe_le` gives the resulting quartic bound.

Small recipes are closed under the recipe operations, so a polynomial bound survives any
sequence of them. The substitutions of a composition map each source to one source, so source
lists keep their lengths, and every source index stays below the total hidden width of the parts.
The field and old output lists of a composite are routed copies, at most as many as the route
lists. The recipe of stage data is small at the length of its encoding.

## Main results

* `Recipe.length_eLocalRecipe_le`: a small recipe is at most `376 * (S + 1) ^ 4` long.
* `Recipe.LocalRecipe.Small.rekey`, `Recipe.LocalRecipe.small_identity`,
  `Recipe.LocalRecipe.Small.compose`: rekeying, identity recipes and composition keep recipes
  small.
* `Recipe.StageData.small_recipe`, `Recipe.CopyStageData.small_recipe`: the recipe of stage
  data is small, at the length of its encoding.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.Recipe

open Turing Turing.MultiTapeTM

/-- A framed list of at most `S` entries, each at most `c * (S + 1) ^ k` long. -/
private theorem length_encList_le_pow {α : Type} (enc : α ↪ List Bool) {l : List α} {S c k : ℕ}
    (hl : l.length ≤ S) (h : ∀ a ∈ l, (enc a).length ≤ c * (S + 1) ^ k) :
    (encList enc l).length ≤ (2 * c + 1) * (S + 1) ^ (k + 1) := by
  have := length_encList_le_mul enc (Nat.le_succ_of_le hl) h
  have : S + 1 ≤ (S + 1) ^ (k + 1) := Nat.le_self_pow (by omega) _
  rw [pow_succ'] at this ⊢
  linarith

/-- The index of a source: its bit index, `0` for a constant. -/
def Src.idx : Src → ℕ
  | .hid i => i
  | .recv i => i
  | .const _ => 0

private theorem length_eSrc_le (s : Src) : (eSrc s).length ≤ s.idx + 3 := by
  cases s <;> simp [eSrc_apply, eSrc_toSum, Src.idx]

/-- A list of at most `S` sources, each of index at most `S`. -/
def SrcsSmall (S : ℕ) (l : List Src) : Prop :=
  l.length ≤ S ∧ ∀ s ∈ l, s.idx ≤ S

/-- A small list of sources is at most `7 * (S + 1) ^ 2` long. -/
private theorem length_encList_eSrc_le {S : ℕ} {l : List Src} (h : SrcsSmall S l) :
    (encList eSrc l).length ≤ 7 * (S + 1) ^ 2 :=
  length_encList_le_pow eSrc (c := 3) (k := 1) h.1 fun s hs => by
    have := length_eSrc_le s
    have := h.2 s hs
    rw [pow_one]
    omega

/-- At most `S` small lists of sources are at most `15 * (S + 1) ^ 3` long. -/
private theorem length_encList_srcs_le {S : ℕ} {ls : List (List Src)} (hl : ls.length ≤ S)
    (h : ∀ l ∈ ls, SrcsSmall S l) : (encList (encList eSrc) ls).length ≤ 15 * (S + 1) ^ 3 :=
  length_encList_le_pow (encList eSrc) (c := 7) (k := 2) hl fun l hl =>
    length_encList_eSrc_le (h l hl)

/-- A selector map whose numbers, encoded tables and source lists are bounded by `S`. -/
structure SelectorMap.Small (S : ℕ) (d : SelectorMap) : Prop where
  copies : d.copies ≤ S
  headerBits : d.headerBits ≤ S
  selectors : d.selectors ≤ S
  anchor : d.anchor ≤ S
  widths : (encList (encList encUnary) d.widths).length ≤ S
  checks : (encList (encProd (encList encUnary) encUnary) d.checks).length ≤ S
  table : (encList (encList encUnary) d.table).length ≤ S
  supplyLength : d.supply.length ≤ S
  demandLength : d.demand.length ≤ S
  supply : ∀ l ∈ d.supply, SrcsSmall S l
  demand : ∀ l ∈ d.demand, SrcsSmall S l

/-- A small selector map is at most `81 * (S + 1) ^ 3` long. -/
private theorem length_eSelectorMap_le {S : ℕ} {d : SelectorMap} (h : d.Small S) :
    (eSelectorMap d).length ≤ 81 * (S + 1) ^ 3 := by
  have := length_encList_srcs_le h.supplyLength h.supply
  have := length_encList_srcs_le h.demandLength h.demand
  have : S + 1 ≤ (S + 1) ^ 3 := Nat.le_self_pow (by omega) _
  have := h.copies
  have := h.headerBits
  have := h.selectors
  have := h.anchor
  have := h.widths
  have := h.checks
  have := h.table
  enc_len [eSelectorMap_apply]

/-- A recipe whose hidden width, list lengths, sources and maps are bounded by `S`. -/
structure LocalRecipe.Small (S : ℕ) (R : LocalRecipe) : Prop where
  hidden : R.hidden ≤ S
  fieldsLength : R.fields.length ≤ S
  oldOutLength : R.oldOut.length ≤ S
  mapsLength : R.maps.length ≤ S
  fields : ∀ l ∈ R.fields, SrcsSmall S l
  oldOut : ∀ l ∈ R.oldOut, SrcsSmall S l
  maps : ∀ d ∈ R.maps, d.Small S

-- A one-map recipe exercises both structures and the source-index bound.
private example :
    LocalRecipe.Small 1
      ⟨1, [[.hid 0]], [⟨1, 0, 1, 0, [[.recv 0]], [], [], [[.hid 0]], []⟩], []⟩ := by
  constructor
  · decide
  · decide
  · decide
  · decide
  · simp [SrcsSmall, Src.idx]
  · simp
  · simp only [List.mem_singleton, forall_eq]
    constructor <;> simp [SrcsSmall, Src.idx]

/-- **A small recipe is at most `376 * (S + 1) ^ 4` long.** -/
theorem length_eLocalRecipe_le {S : ℕ} {R : LocalRecipe} (h : R.Small S) :
    (eLocalRecipe R).length ≤ 376 * (S + 1) ^ 4 := by
  have := length_encList_srcs_le h.fieldsLength h.fields
  have := length_encList_srcs_le h.oldOutLength h.oldOut
  have : (encList eSelectorMap R.maps).length ≤ 163 * (S + 1) ^ 4 :=
    length_encList_le_pow eSelectorMap (c := 81) (k := 3) h.mapsLength
      fun d hd => length_eSelectorMap_le (h.maps d hd)
  have : (S + 1) ^ 3 ≤ (S + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
  have : S + 1 ≤ (S + 1) ^ 4 := Nat.le_self_pow (by omega) _
  have := h.hidden
  enc_len [eLocalRecipe_apply, LocalRecipe.tuple]

/-! ### Small recipes -/

private theorem SrcsSmall.mono {S T : ℕ} {l : List Src} (h : SrcsSmall S l) (hST : S ≤ T) :
    SrcsSmall T l :=
  ⟨h.1.trans hST, fun s hs => (h.2 s hs).trans hST⟩

private theorem SrcsSmall.nil (S : ℕ) : SrcsSmall S [] :=
  ⟨by simp, by simp⟩

private theorem SrcsSmall.map {S : ℕ} {l : List Src} {f : Src → Src} (hl : l.length ≤ S)
    (hf : ∀ s ∈ l, (f s).idx ≤ S) : SrcsSmall S (l.map f) :=
  ⟨by simpa using hl, by simpa using hf⟩

/-- An entry of a list of small source lists, read with the empty default, is small. -/
private theorem SrcsSmall.getD {S : ℕ} {ls : List (List Src)} (h : ∀ l ∈ ls, SrcsSmall S l)
    (i : ℕ) : SrcsSmall S (ls.getD i []) :=
  (List.getD_mem_or ls i []).elim (h _) (·.symm ▸ SrcsSmall.nil S)

private theorem SelectorMap.Small.mono {S T : ℕ} {d : SelectorMap} (h : d.Small S)
    (hST : S ≤ T) : d.Small T := by
  cases h
  constructor
  all_goals first
    | exact le_trans (by assumption) hST
    | exact fun l hl => (by assumption : ∀ l ∈ _, SrcsSmall S l) l hl |>.mono hST

/-- Substituting sources keeps a map small, when the substituted sources are small. -/
private theorem SelectorMap.Small.subst {S : ℕ} {d : SelectorMap} (h : d.Small S)
    {f : Src → Src} (hsup : ∀ l ∈ d.supply, ∀ s ∈ l, (f s).idx ≤ S)
    (hdem : ∀ l ∈ d.demand, ∀ s ∈ l, (f s).idx ≤ S) : (d.subst f).Small S :=
  { h with
    supplyLength := by simpa [SelectorMap.subst] using h.supplyLength
    demandLength := by simpa [SelectorMap.subst] using h.demandLength
    supply := List.forall_mem_map.mpr fun l hl => SrcsSmall.map (h.supply l hl).1 (hsup l hl)
    demand := List.forall_mem_map.mpr fun l hl => SrcsSmall.map (h.demand l hl).1 (hdem l hl) }

namespace LocalRecipe

/-- A recipe small for `S` is small for every larger bound. -/
theorem Small.mono {S T : ℕ} {R : LocalRecipe} (h : R.Small S) (hST : S ≤ T) : R.Small T := by
  cases h
  constructor
  all_goals first
    | exact le_trans (by assumption) hST
    | exact fun l hl => ((by assumption : ∀ l ∈ _, SrcsSmall S l) l hl).mono hST
    | exact fun d hd => ((by assumption : ∀ d ∈ R.maps, SelectorMap.Small S d) d hd).mono hST

/-- The empty recipe is small. -/
theorem small_empty (S : ℕ) : empty.Small S := by
  constructor <;> simp [empty]

/-- The lower recipe at any owner of small recipes is small. -/
private theorem small_lowerAt {S : ℕ} {Ra : List LocalRecipe} (h : ∀ R ∈ Ra, R.Small S)
    (i : ℕ) : (lowerAt Ra i).Small S :=
  (List.getD_mem_or Ra i empty).elim (h _) fun hm =>
    show (Ra.getD i empty).Small S from hm.symm ▸ small_empty S

/-- A rekeyed small recipe is small, for a route of at most `S` fields. -/
theorem Small.rekey {S : ℕ} {R : LocalRecipe} (h : R.Small S) {route : List (Option ℕ)}
    (hroute : route.length ≤ S) : (R.rekey route).Small S :=
  { h with
    fieldsLength := by simpa using hroute
    fields := List.forall_mem_map.mpr fun
      | none, _ => SrcsSmall.nil S
      | some p, _ => SrcsSmall.getD h.fields p }

/-- An identity recipe with at most `S` fields and width is small, for positive `S`. -/
theorem small_identity {S fields width : ℕ} (hf : fields ≤ S) (hw : width ≤ S) (hS : 1 ≤ S) :
    (identity fields width).Small S where
  hidden := Nat.zero_le _
  fieldsLength := by simpa using hf
  oldOutLength := by simpa using hS
  mapsLength := Nat.zero_le _
  fields l hl := (List.mem_replicate.mp hl).2 ▸ SrcsSmall.nil S
  oldOut := List.forall_mem_singleton.mpr
    ⟨by simpa using hw, List.forall_mem_map.mpr fun i hi => (List.mem_range.mp hi).le.trans hw⟩
  maps _ h := by simp [identity] at h

/-! #### Composition -/

variable {S : ℕ} {Rb : LocalRecipe} {Ra : List LocalRecipe}

/-- The sum of a function over the lower recipes at the first `n` owners is at most its sum over
the list, when it vanishes on the empty recipe. -/
private theorem sum_range_lowerAt_le (f : LocalRecipe → ℕ) (hf : f .empty = 0) :
    ∀ (Ra : List LocalRecipe) (n : ℕ),
      ((List.range n).map fun l => f (lowerAt Ra l)).sum ≤ (Ra.map f).sum
  | [], n => by simp [lowerAt, hf]
  | R :: Ra, 0 => by simp
  | R :: Ra, n + 1 => by
    rw [List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map, List.sum_cons, Function.comp_def, lowerAt,
      List.getD_cons_zero, List.getD_cons_succ]
    exact Nat.add_le_add_left (sum_range_lowerAt_le f hf Ra n) _

private theorem lowerOffset_succ (Rb : LocalRecipe) (Ra : List LocalRecipe) (i : ℕ) :
    lowerOffset Rb Ra (i + 1) = lowerOffset Rb Ra i + (lowerAt Ra i).hidden := by
  simp only [lowerOffset, List.range_succ, List.map_append, List.sum_append, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil]
  omega

private theorem lowerOffset_le (Rb : LocalRecipe) (Ra : List LocalRecipe) (n : ℕ) :
    lowerOffset Rb Ra n ≤ Rb.hidden + (Ra.map (·.hidden)).sum :=
  Nat.add_le_add_left (sum_range_lowerAt_le (·.hidden) rfl Ra n) _

private theorem idx_upperSubst_le (Rb : LocalRecipe) (s : Src) :
    (Rb.upperSubst s).idx ≤ s.idx := by
  cases s with
  | hid i => dsimp only [upperSubst, Src.subst]; split_ifs <;> simp [Src.idx]
  | _ => simp [upperSubst, Src.subst, Src.idx]

/-- Every lower source has a small index in the composite. -/
private theorem idx_lowerSubst_le (hb : Rb.Small S)
    (hh : Rb.hidden + (Ra.map (·.hidden)).sum ≤ S) (i : ℕ) (s : Src) :
    (lowerSubst Rb Ra i s).idx ≤ S := by
  cases s with
  | hid j =>
    simp only [lowerSubst, Src.subst]
    split_ifs with hj
    · have := lowerOffset_le Rb Ra (i + 1)
      rw [lowerOffset_succ] at this
      simp only [Src.idx]
      omega
    · simp [Src.idx]
  | recv j =>
    simp only [lowerSubst, Src.subst]
    exact (idx_upperSubst_le Rb _).trans <|
      (List.getD_mem_or (Rb.oldOut.getD i []) j (.const false)).elim
        ((SrcsSmall.getD hb.oldOut i).2 _) (·.symm ▸ Nat.zero_le _)
  | const b => simp [lowerSubst, Src.subst, Src.idx]

/-- The hidden width of a composite is at most the hidden widths of its parts. -/
theorem compose_hidden_le (Rb : LocalRecipe) (Ra : List LocalRecipe) (route : Route) :
    (Rb.compose Ra route).hidden ≤ Rb.hidden + (Ra.map (·.hidden)).sum :=
  lowerOffset_le Rb Ra _

/-- The maps of a composite are at most the maps of its parts. -/
theorem compose_maps_le (Rb : LocalRecipe) (Ra : List LocalRecipe) (route : Route) :
    (Rb.compose Ra route).maps.length ≤ Rb.maps.length + (Ra.map (·.maps.length)).sum := by
  have := sum_range_lowerAt_le (·.maps.length) rfl Ra Rb.oldOut.length
  simp only [compose, List.length_append, List.length_map, List.length_flatMap]
  omega

/-- **Composition keeps recipes small**, when the hidden widths and the maps of the upper and
lower recipes add up to at most `S` and the route lists have at most `S` entries. -/
theorem Small.compose (hb : Rb.Small S) (ha : ∀ R ∈ Ra, R.Small S)
    (hh : Rb.hidden + (Ra.map (·.hidden)).sum ≤ S)
    (hm : Rb.maps.length + (Ra.map (·.maps.length)).sum ≤ S) {route : Route}
    (hf : route.fields.length ≤ S) (ho : route.old.length ≤ S) :
    (Rb.compose Ra route).Small S where
  hidden := (compose_hidden_le Rb Ra route).trans hh
  fieldsLength := by simpa [LocalRecipe.compose] using hf
  oldOutLength := by simpa [LocalRecipe.compose] using ho
  mapsLength := (compose_maps_le Rb Ra route).trans hm
  fields l hl := by
    obtain ⟨r, -, rfl⟩ := List.mem_map.mp hl
    rcases r with p | ⟨i, q⟩
    · have hp := SrcsSmall.getD hb.fields p
      exact SrcsSmall.map hp.1 fun s hs => (idx_upperSubst_le Rb s).trans (hp.2 s hs)
    · exact SrcsSmall.map (SrcsSmall.getD (small_lowerAt ha i).fields q).1
        fun s _ => idx_lowerSubst_le hb hh i s
  oldOut := List.forall_mem_map.mpr fun r _ =>
    SrcsSmall.map (SrcsSmall.getD (small_lowerAt ha r.1).oldOut r.2).1
      fun s _ => idx_lowerSubst_le hb hh r.1 s
  maps d hd := by
    simp only [LocalRecipe.compose, List.mem_append, List.mem_map, List.mem_flatMap] at hd
    rcases hd with ⟨d', hd', rfl⟩ | ⟨i, -, d', hd', rfl⟩
    · have h' := hb.maps d' hd'
      exact h'.subst (fun l hl s hs => (idx_upperSubst_le Rb s).trans ((h'.supply l hl).2 s hs))
        (fun l hl s hs => (idx_upperSubst_le Rb s).trans ((h'.demand l hl).2 s hs))
    · exact ((small_lowerAt ha i).maps d' hd').subst (fun _ _ s _ => idx_lowerSubst_le hb hh i s)
        (fun _ _ s _ => idx_lowerSubst_le hb hh i s)

end LocalRecipe

/-! ### Small leaves -/

private theorem idx_le_of_mem_direct {p : Piece} {s : Src} (h : s ∈ p.direct) :
    s.idx ≤ (ePiece p).length := by
  cases p <;> simp only [Piece.direct, List.mem_map, List.mem_range, List.mem_replicate,
    List.not_mem_nil] at h
  case zero => exact h.2 ▸ Nat.zero_le _
  all_goals
    obtain ⟨i, hi, rfl⟩ := h
    simp [Src.idx, ePiece_apply, ePiece_toSum]
    omega

/-- The pieces of an entry of field pieces read with the empty default. -/
private theorem length_getD_le (fields : List (List Piece)) (k : ℕ) :
    (encList ePiece (fields.getD k [])).length ≤ (eFieldPieces fields).length :=
  (List.getD_mem_or fields k []).elim (length_le_encList_of_mem _) (·.symm ▸ Nat.zero_le _)

/-- The sources of field pieces are small, when the pieces and the direct fields are short. -/
private theorem srcsSmall_fieldSrc {fields : List (List Piece)} {pieces : List Piece} {P : ℕ}
    (hlen : (encList ePiece pieces).length ≤ P) (hF : (eFieldPieces fields).length ≤ P) :
    SrcsSmall P (fieldSrc fields pieces) := by
  refine ⟨?_, fun s hs => ?_⟩
  · rw [fieldSrc, List.length_flatMap]
    refine (List.sum_le_sum fun p _ => ?_).trans
      ((sum_length_le_length_encList ePiece pieces).trans hlen)
    cases p <;> simp [Piece.resolve, Piece.direct, ePiece_apply, ePiece_toSum] <;> omega
  obtain ⟨p, hp, hs⟩ := List.mem_flatMap.mp hs
  cases p with
  | slice ks off w =>
    have hs := List.mem_of_mem_drop (List.mem_of_mem_take hs)
    simp only [List.mem_flatMap, baseField] at hs
    obtain ⟨k, -, p', hp', hs⟩ := hs
    rcases List.getD_mem_or fields k [] with hk | hk
    · exact (idx_le_of_mem_direct hs).trans (((length_le_encList_of_mem _ hp').trans
        (length_le_encList_of_mem _ hk)).trans hF)
    · simp only [hk, List.not_mem_nil] at hp'
  | _ => exact (idx_le_of_mem_direct hs).trans ((length_le_encList_of_mem _ hp).trans hlen)

private theorem small_supply {fields : List (List Piece)} {P : ℕ}
    (hF : (eFieldPieces fields).length ≤ P) (supply : List ℕ) :
    ∀ l ∈ supply.map (fun k => fieldSrc fields (fields.getD k [])), SrcsSmall P l :=
  List.forall_mem_map.mpr fun k _ => srcsSmall_fieldSrc ((length_getD_le fields k).trans hF) hF

/-- The selector map of a map specification is small. -/
private theorem MapSpec.small_toSelectorMap {fields : List (List Piece)} {d : MapSpec} {P : ℕ}
    (hd : (eMapSpec d).length ≤ P) (hF : (eFieldPieces fields).length ≤ P) :
    (d.toSelectorMap fields).Small P := by
  have := length_le_length_encList encUnary d.supply
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, small_supply hF d.supply, ?_⟩
  all_goals try first
    | enc_len [eMapSpec_apply] at hd ⊢
    | (simp only [MapSpec.toSelectorMap, List.length_map, List.length_range];
        enc_len [eMapSpec_apply] at hd ⊢)
  intro l hl
  simp only [MapSpec.toSelectorMap, List.mem_map, List.mem_range] at hl
  obtain ⟨i, -, rfl⟩ := hl
  have hsrc := srcsSmall_fieldSrc (pieces := fields.getD d.demand [])
    ((length_getD_le fields _).trans hF) hF
  exact ⟨(List.length_take_le ..).trans (by enc_len [eMapSpec_apply] at hd ⊢),
    fun s hs => hsrc.2 s (List.mem_of_mem_drop (List.mem_of_mem_take hs))⟩

/-- The selector map of a map specification with output pieces is small. -/
private theorem CopyMapSpec.small_toSelectorMap {fields : List (List Piece)} {d : CopyMapSpec}
    {P : ℕ} (hd : (eCopyMapSpec d).length ≤ P) (hF : (eFieldPieces fields).length ≤ P) :
    (d.toSelectorMap fields).Small P := by
  have := length_le_length_encList encUnary d.supply
  have := length_le_length_encList (encList ePiece) d.demand
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, small_supply hF d.supply, ?_⟩
  all_goals try first
    | enc_len [eCopyMapSpec_apply, eFieldPieces] at hd ⊢
    | (simp only [CopyMapSpec.toSelectorMap, List.length_map];
        enc_len [eCopyMapSpec_apply, eFieldPieces] at hd ⊢)
  exact List.forall_mem_map.mpr fun _ hp =>
    srcsSmall_fieldSrc (((length_le_encList_of_mem _ hp).trans
      (eCopyMapSpec_demand_length_le d)).trans hd) hF

/-- Both kinds of stage resolve their fields and outputs identically; only the encoding and
interpretation of each selector map depend on the stage. -/
private theorem small_stage {α : Type} (enc : α ↪ List Bool) {P hidden : ℕ}
    {fields oldOut : List (List Piece)} {maps : List α} (resolve : α → SelectorMap)
    (hresolve : ∀ d, (enc d).length ≤ P → (eFieldPieces fields).length ≤ P →
      (resolve d).Small P)
    (hP : (encProd encUnary (encProd eFieldPieces (encProd (encList enc) eFieldPieces))
      (hidden, fields, maps, oldOut)).length ≤ P) :
    LocalRecipe.Small P
      { hidden, fields := fields.map (fieldSrc fields), maps := maps.map resolve,
        oldOut := oldOut.map (fieldSrc fields) } := by
  simp only [length_encProd, encUnary_apply, List.length_replicate] at hP
  have hF : (eFieldPieces fields).length ≤ P := by omega
  have hM : (encList enc maps).length ≤ P := by omega
  have hO : (eFieldPieces oldOut).length ≤ P := by omega
  exact ⟨show hidden ≤ P by omega,
    by simpa using (length_le_length_encList (encList ePiece) fields).trans hF,
    by simpa using (length_le_length_encList (encList ePiece) oldOut).trans hO,
    by simpa using (length_le_length_encList enc maps).trans hM,
    List.forall_mem_map.mpr fun f hf =>
      srcsSmall_fieldSrc ((length_le_encList_of_mem _ hf).trans hF) hF,
    List.forall_mem_map.mpr fun f hf =>
      srcsSmall_fieldSrc ((length_le_encList_of_mem _ hf).trans hO) hF,
    List.forall_mem_map.mpr fun d hd =>
      hresolve d ((length_le_encList_of_mem _ hd).trans hM) hF⟩

/-- **The recipe of stage data is small**, at the length of its encoding. -/
theorem StageData.small_recipe (D : StageData) : D.recipe.Small (eStageData D).length :=
  small_stage eMapSpec (MapSpec.toSelectorMap D.fields) (fun _ => MapSpec.small_toSelectorMap)
    le_rfl

/-- **The recipe of copy stage data is small**, at the length of its encoding. -/
theorem CopyStageData.small_recipe (D : CopyStageData) :
    D.recipe.Small (eCopyStageData D).length :=
  small_stage eCopyMapSpec (CopyMapSpec.toSelectorMap D.pieces)
    (fun _ => CopyMapSpec.small_toSelectorMap) le_rfl

end Cslib.Circuits.Frontier.ShrinkPacking.Recipe
