/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Electrical.NetlistCertificate
public import CslibFrontier.Languages.Electrical.NetlistPrint.Cards

/-!
# Printing netlists, with a round-trip theorem

A printer `Cslib.Electrical.Text.print` for the netlists read by
`Cslib.Electrical.Text.parse`, and the theorem that the reader reads back what the printer
writes: `parse (print P) = .ok P` for every `P` in the printable normal form
(`Cslib.Electrical.Text.parse_print`). This is one direction only: it is not proved here that
every netlist that `parse` returns is in the normal form, so the theorem applies to a netlist
once its normal form is checked (`isPrintable` is decidable; the tests check it for the RC
filter read from its text). With it, the guarantee of the end-to-end checker holds
for a netlist built in Lean from the acceptance of a certificate against its printed text, so
that for such netlists the reader drops out of the trusted base: what remains is this printer,
which writes one line per branch and per probe in the grammar of
`CslibFrontier.Languages.Electrical.NetlistText` (with decimal formatting in
`CslibFrontier.Languages.Electrical.NetlistPrint.Value` and card-level printing/parsing in
`CslibFrontier.Languages.Electrical.NetlistPrint.Cards`, both re-exported here).

**The text.** `print P` writes the title line `.title netlist`, then a line per branch,
`name n+ n- [nc+ nc-] [dc] value [ac]` (with `dc` for a source), a line `.probe v p q` or
`.probe i name` per probe, and `.end`. Nodes are written with their names in `P.nodeNames`
(`0` for the ground). A value `q` whose denominator divides a power of ten is written as the
integer `q 10ᵏ` followed by `e-k` (or as an integer).

**The normal form** (`Cslib.Electrical.Text.ParsedNetlist.isPrintable`) is the form the reader
is designed to produce (not proved here): the node names are well formed, not `0` and distinct
up to case, and the nodes are numbered in order of first appearance; the branch names are well
formed, distinct up to case, one per branch, and start with the letter of their element; the
input ports are numbered in the order of their sources; every value has a decimal expansion; and
every probe refers to an existing node or branch.

## Main definitions

* `Cslib.Electrical.Text.print`, `Cslib.Electrical.Text.printValue`.
* `Cslib.Electrical.Text.ParsedNetlist.isPrintable`.

## Main statements

* `Cslib.Electrical.Text.value?_printValue`: values are read back.
* `Cslib.Electrical.Text.parse_printCards`: the reader reads back printed cards before resolving
  their names (`Card.Printable`).
* `Cslib.Electrical.Text.parse_print`: the round trip.
* `Cslib.Electrical.Text.guarantee_of_checkText_print`: the end-to-end guarantee for a netlist
  from the acceptance of a certificate against its printed text.
-/

public section

namespace Cslib.Electrical.Text

/-! ### The printer -/

/-- The name of node `k`. -/
@[expose] def nodeName (names : List (List Char)) (k : ℕ) : List Char :=
  if k = 0 then ['0'] else names.getD (k - 1) []

/-- The value of an element. -/
@[expose] def elemValue : Element → ℚ
  | .resistor v | .capacitor v | .inductor v | .voltageSource v _ | .currentSource v _
  | .vccs v _ _ | .vcvs v _ _ => v

/-- The input port of an element. -/
@[expose] def elemInput : Element → Option ℕ
  | .voltageSource _ input | .currentSource _ input => input
  | _ => none

/-- The nodes of a branch: its terminals, then the control nodes of a controlled source. -/
@[expose] def branchNodes (br : Branch) : List ℕ :=
  br.pos :: br.neg :: match br.elem with
    | .vccs _ cp cn | .vcvs _ cp cn => [cp, cn]
    | _ => []

/-- The element card of a branch with name `name`. -/
@[expose] def branchCard (names : List (List Char)) (name : List Char) (br : Branch) : Card :=
  .element name ((branchNodes br).map (nodeName names)) (elemValue br.elem)
    (elemInput br.elem).isSome

/-- The card of a probe. -/
@[expose] def probeCardOf (P : ParsedNetlist) : Probe → Card
  | .voltage p q => .probeV (nodeName P.nodeNames p) (nodeName P.nodeNames q)
  | .current b => .probeI (P.branchNames.getD b [])

/-- The cards of a netlist: its branches, then its probes. -/
@[expose] def toCards (P : ParsedNetlist) : List Card :=
  List.zipWith (branchCard P.nodeNames) P.branchNames P.netlist.branches ++
    P.probes.map (probeCardOf P)

/-- **The printer.** -/
@[expose] def print (P : ParsedNetlist) : String := String.ofList (printCards (toCards P))

/-! ### The normal form -/

/-- The letter of an element. -/
@[expose] def elemLetter : Element → Char
  | .resistor _ => 'r' | .capacitor _ => 'c' | .inductor _ => 'l'
  | .voltageSource _ _ => 'v' | .currentSource _ _ => 'i' | .vccs _ _ _ => 'g'
  | .vcvs _ _ _ => 'e'

/-- The nonzero node numbers of the branches, in order. -/
@[expose] def nodeRefIdx (c : Netlist) : List ℕ :=
  c.branches.flatMap fun br => (branchNodes br).filter (· != 0)

/-- **The printable normal form**, the form the reader is designed to produce (that every parse
has it is not proved); see the module documentation. -/
@[expose] def ParsedNetlist.isPrintable (P : ParsedNetlist) : Bool :=
  P.netlist.nodes == P.nodeNames.length &&
    P.nodeNames.all (fun w => isNodeName w && w != ['0']) && (P.nodeNames.map lower).Nodup &&
    (nodeRefIdx P.netlist).eraseDups == List.range' 1 P.nodeNames.length &&
    P.branchNames.length == P.netlist.branches.length &&
    (List.zip P.branchNames P.netlist.branches).all (fun nb =>
      isName nb.1 && (nb.1.head?.map Char.toLower) == some (elemLetter nb.2.elem)) &&
    (P.branchNames.map lower).Nodup &&
    P.netlist.branches.filterMap (fun br => elemInput br.elem) == List.range P.netlist.inputs &&
    P.netlist.branches.all (fun br => isDecimal (elemValue br.elem)) &&
    P.probes.all (·.check P.netlist)

section RoundTrip


/-! ### Resolving the printed names -/

/-- `eraseDups` commutes with a map that is injective on the list. -/
private theorem eraseDups_map {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (f : α → β) : ∀ (l : List α), Set.InjOn f {x | x ∈ l} →
      (l.map f).eraseDups = l.eraseDups.map f
  | [], _ => rfl
  | a :: l, hf => by
    have hfil : (l.map f).filter (fun b => !b == f a) = (l.filter fun b => !b == a).map f := by
      rw [List.filter_map]
      exact congrArg (List.map f) <| List.filter_congr fun x hx => by
        simp [hf.eq_iff (List.mem_cons_of_mem _ hx) List.mem_cons_self]
    rw [List.map_cons, List.eraseDups_cons, List.eraseDups_cons, List.map_cons, hfil,
      eraseDups_map f _ <| hf.mono fun _ hx => List.mem_cons_of_mem _ (List.mem_of_mem_filter hx)]
termination_by l => l.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

private theorem nodeName_of_pos {names : List (List Char)} {k : ℕ}
    (hk0 : k ≠ 0) (hk : k ≤ names.length) :
    nodeName names k = names[k - 1]'(by omega) := by
  simp [nodeName, hk0, List.getD_eq_getElem?_getD, show k - 1 < names.length by omega]

private theorem map_nodeName_range' (names : List (List Char)) :
    (List.range' 1 names.length).map (nodeName names) = names := by
  refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
  simp [nodeName, List.getD_eq_getElem?_getD, h₂]

private theorem nodeIndex_nodeName {names : List (List Char)} (hnd : names.Nodup)
    (h0 : ['0'] ∉ names) {k : ℕ} (hk : k ≤ names.length) :
    nodeIndex names (nodeName names k) = k := by
  rcases k with _ | k
  · rfl
  · have hne : names[k] ≠ ['0'] := fun h => h0 (h ▸ List.getElem_mem _)
    simp [nodeName_of_pos (Nat.succ_ne_zero k) hk, nodeIndex, hne, hnd.idxOf_getElem k]

private theorem nodeName_eq_zero {names : List (List Char)} (h0 : ['0'] ∉ names) {k : ℕ} :
    nodeName names k = ['0'] ↔ k = 0 := by
  refine ⟨fun h => ?_, fun h => by simp [h, nodeName]⟩
  by_contra hk
  simp only [nodeName, hk, ↓reduceIte, List.getD_eq_getElem?_getD] at h
  rcases hg : names[k - 1]? with _ | w
  · simp only [hg, Option.getD_none, reduceCtorEq] at h
  · simp only [hg, Option.getD_some] at h
    exact h0 (h ▸ List.mem_of_getElem? hg)

private theorem nodeName_injOn {names : List (List Char)} (hnd : names.Nodup) :
    Set.InjOn (nodeName names) {k | k ∈ List.range' 1 names.length} := by
  intro x hx y hy he
  simp only [Set.mem_ofPred_eq, List.mem_range'_1] at hx hy
  rw [nodeName_of_pos (by omega) (by omega), nodeName_of_pos (by omega) (by omega),
    hnd.getElem_inj_iff] at he
  omega

private theorem toBranch_branchCard {names : List (List Char)} (hnd : names.Nodup)
    (h0 : ['0'] ∉ names)
    {nm : List Char} {br : Branch} {k : ℕ} (hk : ∀ j ∈ branchNodes br, j ≤ names.length)
    (hl : (nm.headD 'x').toLower = elemLetter br.elem)
    (hin : ∀ j, elemInput br.elem = some j → j = k) :
    toBranch names k (branchCard names nm br) = br := by
  obtain ⟨pos, neg, elem⟩ := br
  cases elem with
  | voltageSource v input | currentSource v input =>
    cases input <;> simp_all [toBranch, branchCard, branchNodes, elemLetter, elemValue, elemInput,
      nodeIndex_nodeName hnd h0]
  | _ =>
    simp_all [toBranch, branchCard, branchNodes, elemLetter, elemValue, elemInput,
      nodeIndex_nodeName hnd h0]

private theorem branchesOf_probeCards (P : ParsedNetlist) (names : List (List Char)) (k : ℕ) :
    ∀ ps : List Probe, branchesOf names k (ps.map (probeCardOf P)) = []
  | [] => rfl
  | p :: ps => by cases p <;> exact branchesOf_probeCards P names k ps

private theorem branchesOf_zipWith {names : List (List Char)} (hnd : names.Nodup)
    (h0 : ['0'] ∉ names)
    (rest : List Card) (hrest : ∀ k, branchesOf names k rest = []) :
    ∀ (nms : List (List Char)) (bs : List Branch) (k m : ℕ), nms.length = bs.length →
      (∀ br ∈ bs, ∀ j ∈ branchNodes br, j ≤ names.length) →
      (∀ nb ∈ List.zip nms bs, (nb.1.headD 'x').toLower = elemLetter nb.2.elem) →
      bs.filterMap (fun br => elemInput br.elem) = List.range' k m →
      branchesOf names k (List.zipWith (branchCard names) nms bs ++ rest) = bs
  | [], [], k, _, _, _, _, _ => by simpa using hrest k
  | nm :: nms, br :: bs, k, m, hl, hk, hn, hin => by
    have hrec {k' m'} (hin' : bs.filterMap (fun br => elemInput br.elem) = List.range' k' m') :=
      branchesOf_zipWith hnd h0 rest hrest nms bs k' m' (by simpa using hl)
        (fun _ h => hk _ (List.mem_cons_of_mem _ h))
        (fun _ h => hn _ (List.mem_cons_of_mem _ h)) hin'
    have hbr := toBranch_branchCard hnd h0 (k := k) (hk _ List.mem_cons_self)
      (hn _ List.mem_cons_self)
    simp only [List.zipWith_cons_cons, List.cons_append, branchCard, branchesOf]
    rw [← branchCard]
    rcases hi : elemInput br.elem with _ | j
    · simp only [List.filterMap_cons, hi] at hin
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hbr (by simp [hi]), hrec hin]
    · rcases m with _ | m'
      · simp [hi] at hin
      · simp only [List.filterMap_cons, hi, List.range'_succ, List.cons.injEq] at hin
        simp only [Option.isSome_some, ↓reduceIte, hbr (by grind), hrec (by simpa using hin.2)]

private theorem nodeRefs_toCards {P : ParsedNetlist} (h0 : ['0'] ∉ P.nodeNames)
    (hl : P.branchNames.length = P.netlist.branches.length) :
    nodeRefs (toCards P) = (nodeRefIdx P.netlist).map (nodeName P.nodeNames) := by
  have hfil (br : Branch) : ((branchNodes br).map (nodeName P.nodeNames)).filter (· != ['0']) =
      ((branchNodes br).filter (· != 0)).map (nodeName P.nodeNames) := by
    rw [List.filter_map]
    refine congrArg (List.map _) <| List.filter_congr fun k _ => ?_
    rw [Bool.eq_iff_iff]
    simp only [Function.comp_apply, bne_iff_ne, ne_eq, nodeName_eq_zero h0]
  rw [toCards, nodeRefs, List.flatMap_append, ← List.map_uncurry_zip_eq_zipWith,
    List.flatMap_map, List.flatMap_map,
    (List.flatMap_eq_nil_iff (l := P.probes)).2 (fun p _ => by cases p <;> rfl),
    List.append_nil, nodeRefIdx, List.map_flatMap]
  simp only [Function.uncurry, branchCard, hfil]
  simpa [List.flatMap_map] using congrArg
    (List.flatMap fun br => ((branchNodes br).filter (· != 0)).map (nodeName P.nodeNames))
    (List.map_snd_zip hl.ge)

private theorem elementNames_toCards {P : ParsedNetlist}
    (hl : P.branchNames.length = P.netlist.branches.length) :
    elementNames (toCards P) = P.branchNames := by
  simp only [toCards, elementNames, List.filterMap_append, ← List.map_uncurry_zip_eq_zipWith,
    List.filterMap_map, Function.comp_def, Function.uncurry, branchCard]
  rw [show (fun x : List Char × Branch => some x.1) = some ∘ Prod.fst from rfl,
    ← List.filterMap_map, List.filterMap_some, List.map_fst_zip hl.le,
    (List.filterMap_eq_nil_iff (l := P.probes)).2 (fun p _ => by cases p <;> rfl),
    List.append_nil]

private theorem inputCount_toCards {P : ParsedNetlist}
    (hl : P.branchNames.length = P.netlist.branches.length) :
    inputCount (toCards P) =
      (P.netlist.branches.filterMap fun br => elemInput br.elem).length := by
  have hlen (bs : List Branch) :
      (bs.filter fun br => (elemInput br.elem).isSome).length =
        (bs.filterMap fun br => elemInput br.elem).length := by
    induction bs with
    | nil => rfl
    | cons br bs ih => cases h : elemInput br.elem <;> simp [h, ih]
  rw [toCards, inputCount, List.filter_append, List.length_append,
    ← List.map_uncurry_zip_eq_zipWith, List.filter_map, List.filter_map,
    (List.filter_eq_nil_iff (l := P.probes)).2 (fun p _ => by cases p <;> simp [probeCardOf]),
    List.map_nil, List.length_nil, Nat.add_zero, List.length_map]
  change ((P.branchNames.zip P.netlist.branches).filter
    ((fun br => (elemInput br.elem).isSome) ∘ Prod.snd)).length = _
  rw [← List.length_map (f := Prod.snd), ← List.filter_map, List.map_snd_zip hl.ge, hlen]

private theorem mapM_toProbe {P : ParsedNetlist} (hnd : P.nodeNames.Nodup)
    (h0 : ['0'] ∉ P.nodeNames)
    (hbnd : P.branchNames.Nodup) (hn : P.netlist.nodes = P.nodeNames.length)
    (hl : P.branchNames.length = P.netlist.branches.length) :
    ∀ ps : List Probe, (∀ p ∈ ps, p.check P.netlist = true) →
      (ps.map (probeCardOf P)).mapM (toProbe P.nodeNames P.branchNames) = .ok ps
  | [], _ => rfl
  | p :: ps, h => by
    have hmem {k} (hk : k ≤ P.nodeNames.length) :
        nodeName P.nodeNames k = ['0'] ∨ nodeName P.nodeNames k ∈ P.nodeNames :=
      (eq_or_ne k 0).imp (fun hk0 => by simp [hk0, nodeName]) fun hk0 =>
        nodeName_of_pos hk0 hk ▸ List.getElem_mem _
    rw [List.map_cons, List.mapM_cons,
      mapM_toProbe hnd h0 hbnd hn hl ps fun q hq => h q (List.mem_cons_of_mem _ hq)]
    have hp := h p List.mem_cons_self
    cases p with
    | voltage a b =>
      simp only [Probe.check, Bool.and_eq_true, decide_eq_true_eq, hn] at hp
      simp only [probeCardOf, toProbe, hmem hp.1, hmem hp.2, and_self, ↓reduceIte,
        nodeIndex_nodeName hnd h0 hp.1, nodeIndex_nodeName hnd h0 hp.2]
      rfl
    | current b =>
      simp only [Probe.check, decide_eq_true_eq, ← hl] at hp
      simp only [probeCardOf, toProbe, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp,
        Option.getD_some, List.getElem_mem, ↓reduceIte, hbnd.idxOf_getElem b hp]
      rfl

theorem arity_elemLetter (br : Branch) :
    arity (elemLetter br.elem) = (branchNodes br).length := by
  obtain ⟨pos, neg, elem⟩ := br
  cases elem <;> rfl

theorem nodeBound {P : ParsedNetlist}
    (horder : (nodeRefIdx P.netlist).eraseDups = List.range' 1 P.nodeNames.length)
    {br : Branch} (hbr : br ∈ P.netlist.branches) {j : ℕ} (hj : j ∈ branchNodes br) :
    j ≤ P.nodeNames.length := by
  rcases eq_or_ne j 0 with rfl | hj0
  · exact Nat.zero_le _
  · have hmem : j ∈ (nodeRefIdx P.netlist).eraseDups :=
      List.mem_eraseDups.2 (List.mem_flatMap.2 ⟨br, hbr, List.mem_filter.2 ⟨hj, by simp [hj0]⟩⟩)
    rw [horder, List.mem_range'_1] at hmem
    omega

theorem isNodeName_nodeName {names : List (List Char)}
    (hv : ∀ w ∈ names, isNodeName w = true) {k : ℕ} (hk : k ≤ names.length) :
    isNodeName (nodeName names k) = true := by
  rcases eq_or_ne k 0 with rfl | hk0
  · exact (by decide : isNodeName ['0'] = true)
  · rw [nodeName_of_pos hk0 hk]
    exact hv _ (List.getElem_mem _)

/-- A branch name of the normal form starts with its element's letter. -/
private theorem branchName_cons {P : ParsedNetlist}
    (hbn : ∀ nb ∈ List.zip P.branchNames P.netlist.branches, isName nb.1 = true ∧
      Option.map Char.toLower nb.1.head? = some (elemLetter nb.2.elem)) :
    ∀ nb ∈ List.zip P.branchNames P.netlist.branches,
      ∃ c rest, nb.1 = c :: rest ∧ c.toLower = elemLetter nb.2.elem := by
  intro nb hnb
  rcases hnm : nb.1 with _ | ⟨c, rest⟩
  · simpa [hnm] using (hbn nb hnb).2
  · exact ⟨c, rest, rfl, by simpa [hnm] using (hbn nb hnb).2⟩

/-- **The cards of a printable netlist are printable.** -/
theorem toCards_printable {P : ParsedNetlist} (h : P.isPrintable = true) :
    ∀ c ∈ toCards P, c.Printable := by
  simp only [ParsedNetlist.isPrintable, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hn, hv⟩, -⟩, horder⟩, hl⟩, hbn⟩, -⟩, -⟩, hval⟩, hpr⟩ := h
  have hv' : ∀ w ∈ P.nodeNames, isNodeName w = true := fun w hw => (hv w hw).1
  intro c hc
  rcases List.mem_append.1 hc with hc | hc
  · rw [← List.map_uncurry_zip_eq_zipWith, List.mem_map] at hc
    obtain ⟨⟨nm, pos, neg, elem⟩, hnb, rfl⟩ := hc
    obtain ⟨d, rest, hnm, hd⟩ := branchName_cons hbn _ hnb
    have hbr : ⟨pos, neg, elem⟩ ∈ P.netlist.branches := (List.of_mem_zip hnb).2
    refine ⟨d, rest, hnm, (hbn _ hnb).1, by simp [hd, arity_elemLetter ⟨pos, neg, elem⟩], ?_, ?_,
      hval _ hbr, ?_⟩
    · cases elem <;> simp [branchNodes]
    · simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      exact fun j hj => isNodeName_nodeName hv' (nodeBound horder hbr hj)
    · cases elem <;> simp_all [elemInput, elemLetter, isSource]
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hc
    have hpc := hpr p hp
    cases p with
    | voltage a b =>
      simp only [Probe.check, Bool.and_eq_true, decide_eq_true_eq, hn] at hpc
      exact ⟨isNodeName_nodeName hv' hpc.1, isNodeName_nodeName hv' hpc.2⟩
    | current b =>
      simp only [Probe.check, decide_eq_true_eq, ← hl] at hpc
      have hmem : (P.branchNames[b], P.netlist.branches[b]'(hl ▸ hpc)) ∈
          List.zip P.branchNames P.netlist.branches :=
        List.mem_iff_getElem.2 ⟨b, by simp [hpc, ← hl], by simp⟩
      simpa [probeCardOf, Card.Printable, List.getD_eq_getElem?_getD, hpc] using (hbn _ hmem).1

/-- **The round trip** for netlists in the printable normal form: the reader reads back the
text that the printer writes for such a netlist. The converse, that every netlist `parse`
returns is printable, is not stated. -/
theorem parse_print {P : ParsedNetlist} (h : P.isPrintable = true) : parse (print P) = .ok P := by
  have hprint := toCards_printable h
  simp only [ParsedNetlist.isPrintable, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hn, hv⟩, hlow⟩, horder⟩, hl⟩, hbn⟩, hblow⟩, hin⟩, hval⟩, hpr⟩ := h
  have hnd : P.nodeNames.Nodup := hlow.of_map _
  have hbnd : P.branchNames.Nodup := hblow.of_map _
  have h0 : ['0'] ∉ P.nodeNames := fun h => by simpa using (hv _ h).2
  have hfo : ((nodeRefIdx P.netlist).map (nodeName P.nodeNames)).eraseDups = P.nodeNames := by
    rw [eraseDups_map _ _ ((nodeName_injOn hnd).mono fun x hx => by
      simpa [horder] using List.mem_eraseDups.2 hx), horder, map_nodeName_range']
  have hfilter : (toCards P).filter isProbeCard = P.probes.map (probeCardOf P) := by
    rw [toCards, List.filter_append, ← List.map_uncurry_zip_eq_zipWith, List.filter_map,
      List.filter_map,
      List.filter_eq_nil_iff.2 (by simp [Function.uncurry, branchCard, isProbeCard]),
      List.filter_eq_self.2 (fun p _ => by cases p <;> rfl)]
    rfl
  have hletter : ∀ nb ∈ List.zip P.branchNames P.netlist.branches,
      (nb.1.headD 'x').toLower = elemLetter nb.2.elem := fun nb hnb => by
    obtain ⟨c, rest, h1, h2⟩ := branchName_cons hbn nb hnb
    simp [h1, h2]
  rw [print, parse_printCards hprint, resolve, nodeRefs_toCards h0 hl, hfo,
    elementNames_toCards hl]
  dsimp only
  rw [probesOf, hfilter, mapM_toProbe hnd h0 hbnd hn hl P.probes hpr]
  simp only [hlow, hblow, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [inputCount_toCards hl, hin, List.length_range, toCards,
    branchesOf_zipWith hnd h0 _ (fun k => branchesOf_probeCards P _ k _) _ _ 0
      P.netlist.inputs hl (fun _ hbr _ hj => nodeBound horder hbr hj) hletter
      (by rw [hin, List.range_eq_range']), ← hn]

/-- **The guarantee from the printed text.** If a certificate is accepted against the printed
text of a printable netlist `P`, the guarantee holds for `P` itself: the reader is not in the
statement. -/
theorem guarantee_of_checkText_print {P : ParsedNetlist} {cert : NetlistCert}
    (hP : P.isPrintable = true) (h : checkText (print P) cert = true) : cert.Guarantee P :=
  guarantee_of_checkText_of_parse (parse_print hP) h

end RoundTrip

end Cslib.Electrical.Text
