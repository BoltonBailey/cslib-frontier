/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Electrical.NetlistPrint
public import CslibFrontier.Languages.Electrical.DCCertificate
import Mathlib.Data.List.TakeWhile

/-!
# Edits of netlist text, and rejection of ill-posed netlist text

A small language of edits on the netlists read by `Cslib.Electrical.Text.parse`: open a branch,
short a branch, replace an element line or a value, and bypass a named stage. An edit acts on the
lines of a netlist (`Cslib.Electrical.Text.Card`), by element and node **names**, and the edited
netlist is printed as text (`Cslib.Electrical.Text.Edit.text`). That text is the same kind of
object as any other netlist text: `parse` reads it and `checkText` accepts or rejects a
certificate against it.

**The edits** (`Cslib.Electrical.Text.Edit`, applied by `Edit.apply`):

* `open n` removes the element line `n` (the branch is open);
* `short n` removes the element line `n` and merges its two terminals
  (`Cslib.Electrical.Text.mergeNodes`): the second terminal is renamed to the first on every
  line, or the first to `0` if the second is the ground;
* `replace n c` replaces the element line `n` by the line `c`, and `setValue n v` changes the
  value of the element line `n` to `v`;
* `bypass st i o` removes the element lines named in `st` and merges the node `o` into `i`
  (the input of the stage is wired to its output).

`open`, `short`, `replace` and `setValue` of a name with no element line change nothing, and
`bypass` then only merges the two nodes; a client checks that the names exist (`Edit.Names`).

## Main definitions

* `Cslib.Electrical.Text.Edit`, `Edit.apply`, `Edit.text`.
* `Cslib.Electrical.Text.Card.isPrintable`, `Cslib.Electrical.Text.cardsOk`: the decidable form
  of the cards that the printer writes and the reader reads back, in the order of `toCards`.

## Main statements

* `Cslib.Electrical.Text.toCards_of_resolve`: **the reader is faithful on printed cards**: if the
  names of a list of printable cards (element lines, then probe lines) resolve to a netlist `Q`,
  then the cards of `Q` are those cards.
* `Cslib.Electrical.Text.Edit.parse_text` and `Edit.toCards_of_parse_text`: **an edit produces
  the intended netlist**: the edited text reads as the resolution of the edited cards, and the
  netlist it reads is, line by line, the edit applied to the lines of the original.
* The effect of opening and shorting on the lines: `Edit.mem_apply_open`, `Edit.apply_short`,
  `mergeNodes_nodeWords`.
* `Cslib.Electrical.Text.checkText_eq_false_of_check`: a netlist that is not well formed is
  rejected by `checkText` with every certificate.
* `Cslib.Electrical.Text.checkText_eq_false_of_checkDCAmbiguity`: a netlist whose DC equations
  with zero input leave a probe reading undetermined (an ambiguity certificate of
  `CslibFrontier.Languages.Electrical.DCCertificate`) is rejected by `checkText` with every
  certificate: it has no certified stable realization.
-/

public section

open Set Filter Topology Cslib.LinearAlgebra

namespace Cslib.Electrical.Text

/-! ### Cards by name -/

/-- The element name of a card, and `none` for a probe line. -/
@[expose] def Card.elementName? : Card → Option (List Char)
  | .element name .. => some name
  | _ => none

/-- Whether a card is the element line named `n`. -/
@[expose] def Card.isNamed (n : List Char) (c : Card) : Bool := c.elementName? == some n

/-- The node names of a card: the nodes of an element line, the two nodes of a voltage probe. -/
@[expose] def Card.nodeWords : Card → List (List Char)
  | .element _ nodes .. => nodes
  | .probeV p q => [p, q]
  | .probeI _ => []

/-- The node name `w` with `b` renamed to `a`. -/
@[expose] def renameWord (b a w : List Char) : List Char := if w = b then a else w

/-- The card with the node `b` renamed to `a`, on an element line or a voltage probe. -/
@[expose] def Card.renameNode (b a : List Char) : Card → Card
  | .element name nodes v ac => .element name (nodes.map (renameWord b a)) v ac
  | .probeV p q => .probeV (renameWord b a p) (renameWord b a q)
  | .probeI n => .probeI n

/-- **Merging the nodes `a` and `b`**: `b` is renamed to `a` on every line, unless `b` is the
ground `0`, in which case `a` is renamed to `0`. -/
@[expose] def mergeNodes (a b : List Char) (cs : List Card) : List Card :=
  if b = ['0'] then cs.map (Card.renameNode a ['0']) else cs.map (Card.renameNode b a)

/-- The two terminals of an element line. -/
@[expose] def Card.terminals : Card → Option (List Char × List Char)
  | .element _ (p :: q :: _) _ _ => some (p, q)
  | _ => none

/-- An element line with its value changed to `v`. -/
@[expose] def Card.setValue (v : ℚ) : Card → Card
  | .element name nodes _ ac => .element name nodes v ac
  | c => c

/-! ### Edits -/

/-- **An edit of a netlist**, by element and node names. -/
inductive Edit where
  /-- Remove the element line `name`: the branch is open. -/
  | «open» (name : List Char)
  /-- Remove the element line `name` and merge its two terminals: the branch is shorted. -/
  | short (name : List Char)
  /-- Replace the element line `name` by the line `card`. -/
  | replace (name : List Char) (card : Card)
  /-- Change the value of the element line `name` to `value`. -/
  | setValue (name : List Char) (value : ℚ)
  /-- Remove the element lines `stage` and merge the node `output` into `input`: the stage is
  bypassed by a wire from its input to its output. -/
  | bypass (stage : List (List Char)) (input output : List Char)
  deriving @[expose] DecidableEq

namespace Edit

/-- The element names that an edit refers to. -/
@[expose] def names : Edit → List (List Char)
  | .open n | .short n | .replace n _ | .setValue n _ => [n]
  | .bypass st _ _ => st

/-- Whether every element name that the edit refers to names an element line of `cs`. -/
@[expose] def Names (e : Edit) (cs : List Card) : Bool :=
  e.names.all fun n => cs.any (·.isNamed n)

/-- **Applying an edit** to the lines of a netlist. -/
@[expose] def apply : Edit → List Card → List Card
  | .open n, cs => cs.filter (!·.isNamed n)
  | .short n, cs =>
    match (cs.find? (·.isNamed n)).bind Card.terminals with
    | some (p, q) => mergeNodes p q (cs.filter (!·.isNamed n))
    | none => cs
  | .replace n c, cs => cs.map fun d => if d.isNamed n then c else d
  | .setValue n v, cs => cs.map fun d => if d.isNamed n then d.setValue v else d
  | .bypass st i o, cs => mergeNodes i o (cs.filter fun d => !st.any (d.isNamed ·))

/-- **The edited text** of a netlist `P`: the printed lines of `P` with the edit applied. -/
@[expose] def text (e : Edit) (P : ParsedNetlist) : String :=
  String.ofList (printCards (e.apply (toCards P)))

/-! ### Opening and shorting -/

variable {cs : List Card}

/-- **Opening `n`** keeps exactly the lines other than the element line `n`, in order. -/
theorem mem_apply_open {n : List Char} {d : Card} :
    d ∈ (Edit.open n).apply cs ↔ d ∈ cs ∧ d.elementName? ≠ some n := by
  simp [apply, Card.isNamed]

/-- **Shorting `n`**: if the first element line named `n` has the terminals `p` and `q`, the
edit removes the line `n` and merges `p` and `q`. -/
theorem apply_short {n p q : List Char} {c : Card} (hc : cs.find? (·.isNamed n) = some c)
    (ht : c.terminals = some (p, q)) :
    (Edit.short n).apply cs = mergeNodes p q ((Edit.open n).apply cs) := by
  simp [apply, hc, ht]

end Edit

/-- **After merging, one of the two nodes is gone**: no line of `mergeNodes a b cs` mentions `b`
if `b` is not the ground and differs from `a`, nor `a` if `b` is the ground and `a` is not. -/
theorem mergeNodes_nodeWords {a b : List Char} {cs : List Card} {d : Card}
    (hd : d ∈ mergeNodes a b cs) :
    (b ≠ ['0'] → b ≠ a → b ∉ d.nodeWords) ∧ (b = ['0'] → a ≠ ['0'] → a ∉ d.nodeWords) := by
  simp only [mergeNodes] at hd
  split_ifs at hd <;> obtain ⟨c, -, rfl⟩ := List.mem_map.1 hd
  all_goals cases c <;> grind [Card.renameNode, Card.nodeWords, renameWord]

/-! ### Printable cards -/

/-- `Card.Printable` as a Boolean: well-formed names and nodes, a supported element letter with
its number of nodes, an input port only on a source, and a decimal value. -/
@[expose] def Card.isPrintable : Card → Bool
  | .element [] .. => false
  | .element (c :: rest) nodes v ac =>
    isName (c :: rest) && arity c.toLower == nodes.length && nodes.length != 0 &&
      nodes.all isNodeName && isDecimal v && (!ac || isSource c.toLower)
  | .probeV p q => isNodeName p && isNodeName q
  | .probeI n => isName n

theorem Card.printable_of_isPrintable {c : Card} (h : c.isPrintable = true) : c.Printable := by
  cases c with
  | element name nodes v ac =>
    rcases name with _ | ⟨c, rest⟩
    · cases h
    · simp only [isPrintable, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq,
        List.all_eq_true, Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
      obtain ⟨⟨⟨⟨⟨hn, ha⟩, hl⟩, hnodes⟩, hv⟩, hac⟩ := h
      exact ⟨c, rest, rfl, hn, ha, hl, hnodes, hv, by grind⟩
  | probeV p q | probeI n => simpa [isPrintable, Card.Printable] using h

/-- **Cards in the form of `toCards`**: printable, with all element lines before all probe
lines. -/
@[expose] def cardsOk (cs : List Card) : Bool :=
  cs.all Card.isPrintable && (cs.dropWhile (!isProbeCard ·)).all isProbeCard

/-! ### The reader is faithful on printed cards -/

section Faithful

/-- The name of the node numbered by `nodeIndex` is the node itself, for the ground and the
nodes of the table. -/
private theorem nodeName_nodeIndex {names : List (List Char)} {w : List Char}
    (hw : w = ['0'] ∨ w ∈ names) : nodeName names (nodeIndex names w) = w := by
  rcases hw with rfl | hm
  · rfl
  · by_cases h0 : w = ['0'] <;>
      simp [nodeIndex, nodeName, h0, List.getD_eq_getElem?_getD, List.idxOf_lt_length_of_mem hm]

/-- The element line of the branch read from an element line is that line. -/
private theorem branchCard_toBranch {names : List (List Char)} {k : ℕ} {name : List Char}
    {nodes : List (List Char)} {v : ℚ} {ac : Bool}
    (hp : (Card.element name nodes v ac).isPrintable = true)
    (hn : ∀ w ∈ nodes, w = ['0'] ∨ w ∈ names) :
    branchCard names name (toBranch names k (.element name nodes v ac)) =
      .element name nodes v ac := by
  rcases name with _ | ⟨c, rest⟩
  · cases hp
  simp only [Card.isPrintable, arity, isSource, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq,
    Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hp
  obtain ⟨⟨⟨⟨⟨-, ha⟩, hl⟩, -⟩, -⟩, hac⟩ := hp
  split_ifs at ha with h2 h4
  · rcases nodes with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> try grind
    rcases h2 with (((h | h) | h) | h) | h <;> cases ac <;>
      simp_all [toBranch, branchCard, branchNodes, elemValue, elemInput, nodeName_nodeIndex]
  · rcases nodes with _ | ⟨a, _ | ⟨b, _ | ⟨c', _ | ⟨d, _ | _⟩⟩⟩⟩ <;> try grind
    rcases h4 with h | h <;> cases ac <;>
      simp_all [toBranch, branchCard, branchNodes, elemValue, elemInput, nodeName_nodeIndex]
  · exact absurd ha.symm hl

/-- `branchesOf` ignores probe lines. -/
private theorem branchesOf_append_probes {names : List (List Char)} :
    ∀ (es ps : List Card) (k : ℕ), (∀ c ∈ ps, isProbeCard c = true) →
      branchesOf names k (es ++ ps) = branchesOf names k es
  | [], [], _, _ => rfl
  | [], p :: ps, k, h => by
    cases p with
    | element => cases h _ List.mem_cons_self
    | probeV | probeI =>
      exact branchesOf_append_probes [] ps k fun c hc => h c (List.mem_cons_of_mem _ hc)
  | e :: es, ps, k, h => by
    cases e <;> simp only [List.cons_append, branchesOf] <;> rw [branchesOf_append_probes es ps _ h]

/-- The element lines are read back from their branches and names. -/
private theorem zipWith_branchCard {names : List (List Char)} :
    ∀ (es : List Card) (k : ℕ), (∀ c ∈ es, isProbeCard c = false ∧ c.isPrintable = true) →
      (∀ c ∈ es, ∀ w ∈ c.nodeWords, w = ['0'] ∨ w ∈ names) →
      List.zipWith (branchCard names) (elementNames es) (branchesOf names k es) = es
  | [], _, _, _ => rfl
  | e :: es, k, h, hn => by
    obtain ⟨he, hp⟩ := h e List.mem_cons_self
    cases e with
    | element name nodes v ac =>
      simp only [elementNames, List.filterMap_cons, branchesOf, List.zipWith_cons_cons]
      rw [← elementNames, branchCard_toBranch hp (hn _ List.mem_cons_self),
        zipWith_branchCard es _ (fun c hc => h c (List.mem_cons_of_mem _ hc))
          (fun c hc => hn c (List.mem_cons_of_mem _ hc))]
    | probeV | probeI => cases he

/-- The probe lines are read back from their probes. -/
private theorem map_probeCardOf {Q : ParsedNetlist} {names enames : List (List Char)}
    (hnames : Q.nodeNames = names) (henames : Q.branchNames = enames) :
    ∀ (ps : List Card) (probes : List Probe), ps.mapM (toProbe names enames) = .ok probes →
      probes.map (probeCardOf Q) = ps
  | [], _, rfl => rfl
  | p :: ps, _, h => by
    simp only [List.mapM_cons, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
    split at h <;> try cases h
    rename_i pr hp
    split at h <;> cases h
    rename_i prs hps
    simp only [List.map_cons, map_probeCardOf hnames henames ps prs hps, List.cons.injEq, and_true]
    cases p <;> simp only [toProbe] at hp
    · cases hp
    · split_ifs at hp with hab
      cases hp
      simp [probeCardOf, hnames, nodeName_nodeIndex hab.1, nodeName_nodeIndex hab.2]
    · split_ifs at hp with hm
      cases hp
      simp [probeCardOf, henames, List.getD_eq_getElem?_getD, List.idxOf_lt_length_of_mem hm]

/-- The element names of element lines followed by probe lines are those of the element
lines. -/
private theorem elementNames_append_probes {es ps : List Card}
    (h : ∀ c ∈ ps, isProbeCard c = true) :
    elementNames (es ++ ps) = elementNames es := by
  have hps : elementNames ps = [] := List.filterMap_eq_nil_iff.2 fun c hc => by
    have := h c hc
    cases c <;> simp_all [isProbeCard]
  rw [elementNames, List.filterMap_append, ← elementNames, ← elementNames, hps, List.append_nil]

/-- **The reader is faithful on printed cards.** If printable cards, element lines before probe
lines (`cardsOk`), resolve to the netlist `Q`, then the cards of `Q` are those cards. -/
theorem toCards_of_resolve {cs : List Card} {Q : ParsedNetlist} (hc : cardsOk cs = true)
    (h : resolve cs = .ok Q) : toCards Q = cs := by
  simp only [cardsOk, Bool.and_eq_true, List.all_eq_true] at hc
  obtain ⟨hp, hord⟩ := hc
  set es := cs.takeWhile (!isProbeCard ·)
  set ps := cs.dropWhile (!isProbeCard ·)
  have hsplit : cs = es ++ ps := List.takeWhile_append_dropWhile.symm
  have hes' : ∀ c ∈ es, isProbeCard c = false := fun c hc => by
    simpa using List.mem_takeWhile_imp hc
  simp only [resolve] at h
  split_ifs at h
  split at h <;> cases h
  rename_i probes hpr
  have hfilter : cs.filter isProbeCard = ps := by
    rw [hsplit, List.filter_append, List.filter_eq_nil_iff.2 (by grind),
      List.filter_eq_self.2 hord, List.nil_append]
  rw [probesOf, hfilter] at hpr
  rw [toCards, map_probeCardOf rfl rfl ps probes hpr, hsplit,
    branchesOf_append_probes es ps 0 hord, elementNames_append_probes hord]
  rw [hsplit] at hp
  congr 1
  refine zipWith_branchCard es 0 (fun c hc => ⟨hes' c hc, hp c (List.mem_append_left _ hc)⟩)
    fun c hc w hw => or_iff_not_imp_left.2 fun h0 =>
      List.mem_eraseDups.2 (List.mem_flatMap.2 ⟨c, List.mem_append_left _ hc, by
        have := hes' c hc
        cases c with
        | element => exact List.mem_filter.2 ⟨hw, by simpa using h0⟩
        | probeV | probeI => cases this⟩)

end Faithful

/-! ### Edits produce the intended netlist -/

namespace Edit

variable {e : Edit} {P Q : ParsedNetlist}

/-- **The edited text reads as the edited lines**: if the edited lines are printable, `parse`
reads the edited text as the resolution of their names. -/
theorem parse_text (h : (e.apply (toCards P)).all Card.isPrintable = true) :
    parse (e.text P) = resolve (e.apply (toCards P)) :=
  parse_printCards fun c hc => Card.printable_of_isPrintable (List.all_eq_true.1 h c hc)

/-- **An edit produces the intended netlist.** If the edited lines are printable, element lines
before probe lines, and the edited text reads as the netlist `Q`, then the lines of `Q` are the
lines of `P` with the edit applied, and the edited text is the printed text of `Q`. -/
theorem toCards_of_parse_text (h : cardsOk (e.apply (toCards P)) = true)
    (hQ : parse (e.text P) = .ok Q) :
    toCards Q = e.apply (toCards P) ∧ e.text P = print Q := by
  have hc := toCards_of_resolve h (hQ ▸ (parse_text ((Bool.and_eq_true _ _).mp h).1).symm)
  exact ⟨hc, by rw [text, print, hc]⟩

end Edit

/-! ### Rejection of an ill-posed netlist -/

/-- **A netlist that is not well formed is rejected**: if the netlist that `s` reads fails
`Netlist.check` (for instance a nonpositive resistance), `checkText s cert` fails for every
certificate. -/
theorem checkText_eq_false_of_check {s : String} {P : ParsedNetlist} (hP : parse s = .ok P)
    (hc : P.netlist.check = false) (cert : NetlistCert) : checkText s cert = false := by
  simp [checkText, hP, NetlistCert.check, hc]

/-- **A netlist with an undetermined DC reading has no certified stable realization.** If the
netlist that `s` reads is well formed and an ambiguity certificate is accepted for its DC
equations with zero input and some probe (`Netlist.checkDCAmbiguity`), then `checkText s cert`
fails for every certificate `cert`: an accepted certificate would make every operating point
equal to `cert.z₀`, while the ambiguity gives operating points with different readings. -/
theorem checkText_eq_false_of_checkDCAmbiguity {s : String} {P : ParsedNetlist}
    (hP : parse s = .ok P) (hc : P.netlist.check = true) {p : Probe} {a : DCAmbiguityCert}
    (ha : P.netlist.checkDCAmbiguity (List.replicate P.netlist.inputs 0) p a = true)
    (cert : NetlistCert) : checkText s cert = false := by
  refine Bool.eq_false_iff.2 fun hs => ?_
  have hg := guarantee_of_checkText_of_parse hP hs
  have hu : (fun _ : ℝ => realOfList P.netlist.inputs (List.replicate P.netlist.inputs 0)) = 0 := by
    funext t j
    simp [realOfList, Mathlib.Tactic.Matrix.ofList_apply, List.getD_eq_getElem?_getD]
  have hval (y : ℝ) : p.eval (fun j => realOfList P.netlist.size cert.z₀ (Fin.castAdd _ j))
      (fun b => realOfList P.netlist.size cert.z₀ (Fin.natAdd _ b)) = y := by
    obtain ⟨φ₀, i₀, htr, hy⟩ :=
      P.netlist.exists_isTrajectoryOn_const_eval_eq_of_checkDCAmbiguity hc ha
        (uniqueDiffOn_Ici 0) y
    have hz := tendsto_nhds_unique tendsto_const_nhds (hg.tendsto (hu ▸ htr))
    simpa [← hz] using hy
  linarith [hval 0, hval 1]

end Cslib.Electrical.Text
