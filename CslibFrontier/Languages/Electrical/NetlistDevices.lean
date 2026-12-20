/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Electrical.NetlistDevices.Core
public import CslibFrontier.Languages.Electrical.NetlistPrint
import Mathlib.Data.List.TakeWhile

/-!
# Netlist text with device models: `.model` cards, diodes and level-1 MOSFETs

Readers for netlists with semiconductor devices whose models the netlist itself carries:
`Cslib.Electrical.Text.parseDevices` (the flat format of
`CslibFrontier.Languages.Electrical.NetlistText`) and `Cslib.Electrical.Text.parseHierDevices`
(the hierarchical format of `CslibFrontier.Languages.Electrical.NetlistSubckt`, so that model
cards may come from `.include`d files), a printer `Cslib.Electrical.Text.printDevices` with a
round-trip theorem, and the circuit a parsed netlist describes
(`Cslib.Electrical.Text.ParsedDeviceNetlist.circuit`), with ngspice's device laws
(`CslibFrontier.Languages.Electrical.NonlinearCircuit`). A statement about that circuit is
relative to the models the netlist carries, the same trust as a SPICE simulation of the text.

## The grammar, beyond the linear formats

* **Model cards** (§2.5 of [Vogt2026], p. 55): `.model name type params…`, where `type` is
  `D`, `NMOS` or `PMOS` (in either case) and each parameter is one word `key=value`, with the
  value in the reader's number format. The parameters may be enclosed in parentheses, attached
  to the type (`D(is=1e-14 n=1)`) or not (`D (is=1e-14 n=1)`), as in §2.5, or written without
  them, as in the example of §7.1 (p. 131). Supported parameters, with ngspice's defaults:
  * `D`: `IS` (`10⁻¹⁴` A) and `N` (`1`) (§7.2.1, p. 134), with `N > 0` and `IS ≥ 0`;
  * `NMOS`, `PMOS`: `LEVEL` (`1`, the only level accepted), `VTO` (`0` V), `KP` (`2·10⁻⁵` A/V²),
    `LAMBDA` (`0` 1/V) and `IS` (`10⁻¹⁴` A) (§7.6.2.5, pp. 163–164), with `KP, IS ≥ 0`.

  Any other type, level or parameter (for instance `BV`, `RS`, `GAMMA`, `TOX`), a repeated
  parameter and a malformed card are rejected with a message. Model names are compared up to
  case, and two models whose names differ only in case are rejected.
* **Diodes** (§7.2, p. 132): `Dname n+ n- model [area=value] [m=value]`, with positive area
  (default `1`) and multiplier (default `1`); the model must be a `D` model.
* **MOSFETs** (§7.6.1, p. 159): `Mname nd ng ns nb model [w=value] [l=value] [m=value]`, with
  positive width and length (default `100 µm`, ngspice's `DEFW`, `DEFL`, §11.1.5, p. 320) and
  multiplier (default `1`); the model must be an `NMOS` or `PMOS` model.

  Other instance parameters (`ic=`, `off`, `temp=`, `ad=`, …) are rejected.

Model and device lines may appear anywhere before `.end`; the other lines form a linear netlist
read exactly as by `Cslib.Electrical.Text.parse` (or `parseHier`), so its probes can name only
its own nodes and elements. In the hierarchical reader, model and device lines are read at the
top level and in included files; inside a `.subckt` definition they are rejected (by the linear
reader, as unsupported lines). Device names must differ, up to case, from each other and from
the linear elements' names, and all node names must be distinct up to case.

**Nodes.** The nodes of the linear netlist keep their numbers; the nodes that only devices name
are numbered after them, in order of first appearance on the device lines
(`ParsedDeviceNetlist.nodeNames`).

**Not modelled.** Temperature (`.temp`, `.options` are rejected, so the circuit is at ngspice's
default `27 °C`, which is also the parameters' nominal temperature) and the simulator options
(`GMIN` is its default `10⁻¹²`).

## Main definitions

* `Cslib.Electrical.Text.ParsedDeviceNetlist`, `Cslib.Electrical.Text.parseDevices`,
  `Cslib.Electrical.Text.parseHierDevices`, `Cslib.Electrical.Text.printDevices`.
* `Cslib.Electrical.Text.ParsedDeviceNetlist.devicesOf`, `ParsedDeviceNetlist.circuit`.

## Main statements

* `Cslib.Electrical.Text.parseDevices_printDevices`: the round trip.
* `Cslib.Electrical.Text.parseDevices_eq_parse`: on a text without model and device lines,
  `parseDevices` is `parse`.

## References

* [Vogt2026]: H. Vogt, G. Atkinson, D. Warning, P. Nenzi, *Ngspice User's Manual, Version 46*,
  March 31st, 2026: §2.5 (p. 55), §7.1 (p. 131), §7.2 (p. 132), §7.2.1 (p. 134), §7.6.1
  (p. 159), §7.6.2.5 (pp. 163–164), §11.1.5 (p. 320).
-/

public section

namespace Cslib.Electrical.Text

open Cslib.Electrical.Device

/-! ### Printing -/

/-- The word `key=value`. -/
@[expose] def paramWord (k : List Char) (q : ℚ) : List Char := k ++ '=' :: printValue q

/-- The type word of a MOSFET model. -/
@[expose] def Polarity.word : Polarity → List Char
  | .nmos => "nmos".toList
  | .pmos => "pmos".toList

/-- The words of a model card. -/
@[expose] def modelCardWords (c : ModelCard) : List (List Char) :=
  ".model".toList :: c.name :: match c.kind with
    | .diode is n => ["d".toList, paramWord "is".toList is, paramWord "n".toList n]
    | .mos1 pol vto kp lambda is =>
      [Polarity.word pol, paramWord "level".toList 1,
        paramWord "vto".toList vto, paramWord "kp".toList kp, paramWord "lambda".toList lambda,
        paramWord "is".toList is]

/-- The words of a device line. -/
@[expose] def deviceCardWords : DeviceCard → List (List Char)
  | .diode name a c m area mult =>
    [name, a, c, m, paramWord "area".toList area, paramWord "m".toList mult]
  | .mos1 name d g s b m w l mult =>
    [name, d, g, s, b, m, paramWord "w".toList w, paramWord "l".toList l,
      paramWord "m".toList mult]

/-- **The printer**: the title, the model cards, the device lines, then the linear netlist's
lines as `print` writes them, and `.end`. -/
@[expose] def printDevices (P : ParsedDeviceNetlist) : String :=
  String.ofList (line [".title".toList, "netlist".toList] ++
    (P.models.map modelCardWords ++ P.devices.map deviceCardWords).flatMap line ++
    ((toCards P.linear).flatMap (fun c => line (cardWords c)) ++ line [".end".toList]))

/-- Whether a model card is printable: a well-formed name, decimal and supported values. -/
@[expose] def ModelCard.printable (c : ModelCard) : Bool :=
  isName c.name && c.kind.valid && match c.kind with
    | .diode is n => isDecimal is && isDecimal n
    | .mos1 _ vto kp lambda is => isDecimal vto && isDecimal kp && isDecimal lambda && isDecimal is

/-- Whether a device line is printable: a well-formed name starting with its letter, well-formed
nodes and model name, decimal and supported values. -/
@[expose] def DeviceCard.printable (d : DeviceCard) : Bool :=
  isName d.name && d.nodes.all isNodeName && isName d.model && d.valid && match d with
    | .diode name _ _ _ area mult =>
      (name.headD ' ').toLower == 'd' && isDecimal area && isDecimal mult
    | .mos1 name _ _ _ _ _ w l mult =>
      (name.headD ' ').toLower == 'm' && isDecimal w && isDecimal l && isDecimal mult

/-- **The printable normal form**: a printable linear netlist, printable cards, and the checks
of `checkDevices`. -/
@[expose] def ParsedDeviceNetlist.isPrintable (P : ParsedDeviceNetlist) : Bool :=
  P.linear.isPrintable && P.models.all ModelCard.printable && P.devices.all DeviceCard.printable &&
    (checkDevices P.linear P.models P.devices).toBool

/-! ### The round trip -/

section RoundTrip

/-- The parameter word of a literal key reads back. -/
private theorem param?_lit (k : List Char) (h : isName k = true ∧ '=' ∉ k ∧ lower k = k)
    {q : ℚ} (hq : isDecimal q = true) : param? (paramWord k q) = some (k, q) := by
  have hp : ∀ c ∈ k, (c != '=') = true := fun c hc => bne_iff_ne.2 fun he => h.2.1 (he ▸ hc)
  simp [param?, paramWord, List.span_eq_takeWhile_dropWhile, List.takeWhile_append_of_pos hp,
    List.dropWhile_append_of_pos hp, h.1, value?_printValue hq, h.2.2]

private theorem isWord_paramWord {k : List Char}
    (hk : k.all (fun c => !isBlank c && c != '\n') = true) {q : ℚ} (hq : isDecimal q = true) :
    IsWord (paramWord k q) := by
  refine ⟨by simp [paramWord], fun c hc => ?_⟩
  simp only [paramWord, List.mem_append, List.mem_cons] at hc
  rcases hc with hc | rfl | hc
  · simpa using List.all_eq_true.1 hk c hc
  · decide
  · exact (isWord_printValue hq).2 c hc

private theorem modelWords_plain {t w : List Char} (ht : '(' ∉ t) (hw : w.head? ≠ some '(')
    (ps : List (List Char)) : modelWords t (w :: ps) = .ok (t, w :: ps) := by
  have hp : ∀ x ∈ t, (x != '(') = true := fun x hx => bne_iff_ne.2 fun h => ht (h ▸ hx)
  simp only [modelWords, List.span_eq_takeWhile_dropWhile, List.takeWhile_eq_self_iff.2 hp,
    List.dropWhile_eq_nil_iff.2 hp]
  rcases w with _ | ⟨c, w⟩
  · rfl
  · split <;> simp_all

private theorem modelCard_modelCardWords {c : ModelCard} (h : c.printable = true) :
    modelCard (modelCardWords c).tail = .ok c := by
  obtain ⟨name, kind⟩ := c
  simp only [ModelCard.printable, Bool.and_eq_true] at h
  obtain ⟨⟨hn, hv⟩, hd⟩ := h
  cases kind with
  | diode is n =>
    simp only [Bool.and_eq_true] at hd
    simp only [modelCardWords, List.tail_cons, modelCard, hn, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, modelWords_plain (t := "d".toList) (w := paramWord "is".toList is) (by decide)
        (by simp [paramWord]), params, List.mapM_cons, List.mapM_nil,
      param?_lit "is".toList (by decide) hd.1, param?_lit "n".toList (by decide) hd.2]
    simp [bind, Except.bind, pure, Except.pure, modelKind, checkKeys, lookupParam, lower, hv,
      Except.map]
  | mos1 pol vto kp lambda is =>
    simp only [Bool.and_eq_true] at hd
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hd
    simp only [modelCardWords, List.tail_cons, modelCard, hn, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, modelWords_plain (t := Polarity.word pol) (w := paramWord "level".toList 1)
        (by cases pol <;> decide) (by simp [paramWord]), params, List.mapM_cons, List.mapM_nil,
      param?_lit "level".toList (by decide) (by decide : isDecimal 1),
      param?_lit "vto".toList (by decide) h1, param?_lit "kp".toList (by decide) h2,
      param?_lit "lambda".toList (by decide) h3, param?_lit "is".toList (by decide) h4]
    cases pol <;> simp [bind, Except.bind, pure, Except.pure, modelKind, checkKeys, lookupParam,
      lower, Polarity.word, hv]

private theorem deviceCard_deviceCardWords {d : DeviceCard} (h : d.printable = true) :
    deviceCard d.name (deviceCardWords d).tail = .ok d := by
  cases d <;> simp only [DeviceCard.printable, DeviceCard.name, DeviceCard.nodes, DeviceCard.model,
    List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at h
  · obtain ⟨⟨⟨⟨hn, ha, hc⟩, hm⟩, hv⟩, ⟨hd, harea⟩, hmult⟩ := h
    simp only [deviceCard, deviceCardWords, DeviceCard.name, List.tail_cons, hn, ha, hc, hm,
      hd, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte, params, List.mapM_cons,
      List.mapM_nil, param?_lit "area".toList (by decide) harea,
      param?_lit "m".toList (by decide) hmult]
    simp [bind, Except.bind, pure, Except.pure, checkKeys, lookupParam, hv]
  · obtain ⟨⟨⟨⟨hn, hd', hg, hs, hb⟩, hm⟩, hv⟩, ⟨⟨hhead, hw⟩, hl⟩, hmult⟩ := h
    simp only [deviceCard, deviceCardWords, DeviceCard.name, List.tail_cons, hn, hd', hg, hs, hb,
      hm, hhead, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte, params,
      List.mapM_cons, List.mapM_nil, param?_lit "w".toList (by decide) hw,
      param?_lit "l".toList (by decide) hl, param?_lit "m".toList (by decide) hmult]
    simp [bind, Except.bind, pure, Except.pure, checkKeys, lookupParam, hv]

private theorem isWord_modelCardWords {c : ModelCard} (h : c.printable = true) :
    ∀ w ∈ modelCardWords c, IsWord w := by
  obtain ⟨name, kind⟩ := c
  simp only [ModelCard.printable, Bool.and_eq_true] at h
  cases kind with
  | diode is n =>
    simp only [Bool.and_eq_true] at h
    simpa [modelCardWords] using ⟨isWord_lit (by decide) (by decide), isWord_of_name h.1.1,
      isWord_lit (by decide) (by decide), isWord_paramWord (by decide) h.2.1,
      isWord_paramWord (by decide) h.2.2⟩
  | mos1 pol vto kp lambda is =>
    simp only [Bool.and_eq_true] at h
    simpa [modelCardWords] using ⟨isWord_lit (by decide) (by decide), isWord_of_name h.1.1,
      by cases pol <;> exact isWord_lit (by decide) (by decide),
      isWord_paramWord (by decide) (by decide), isWord_paramWord (by decide) h.2.1.1.1,
      isWord_paramWord (by decide) h.2.1.1.2, isWord_paramWord (by decide) h.2.1.2,
      isWord_paramWord (by decide) h.2.2⟩

private theorem isWord_deviceCardWords {d : DeviceCard} (h : d.printable = true) :
    ∀ w ∈ deviceCardWords d, IsWord w := by
  cases d <;> simp only [DeviceCard.printable, DeviceCard.name, DeviceCard.nodes, DeviceCard.model,
    List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h
  · obtain ⟨⟨⟨⟨hn, ha, hc⟩, hm⟩, -⟩, ⟨-, harea⟩, hmult⟩ := h
    simpa [deviceCardWords] using ⟨isWord_of_name hn, isWord_of_isNodeName ha,
      isWord_of_isNodeName hc, isWord_of_name hm,
      isWord_paramWord (by decide) harea, isWord_paramWord (by decide) hmult⟩
  · obtain ⟨⟨⟨⟨hn, hd', hg, hs, hb⟩, hm⟩, -⟩, ⟨⟨-, hw⟩, hl⟩, hmult⟩ := h
    simpa [deviceCardWords] using ⟨isWord_of_name hn, isWord_of_isNodeName hd',
      isWord_of_isNodeName hg, isWord_of_isNodeName hs, isWord_of_isNodeName hb,
      isWord_of_name hm, isWord_paramWord (by decide) hw, isWord_paramWord (by decide) hl,
      isWord_paramWord (by decide) hmult⟩

private theorem headD_toLower_of_lower_eq {w v : List Char} (h : lower w = v) (hv : v ≠ []) :
    (w.headD ' ').toLower = v.headD ' ' := by
  cases w with
  | nil => simp_all [lower]
  | cons c w =>
    subst h
    rfl

/-- The first letter of a printable device's name, in lower case, is `d` or `m`. -/
private theorem DeviceCard.head_of_printable {d : DeviceCard} (h : d.printable = true) :
    (d.name.headD ' ').toLower = 'd' ∨ (d.name.headD ' ').toLower = 'm' := by
  cases d <;> simp_all [DeviceCard.printable, DeviceCard.name]

private theorem deviceCardWords_eq (d : DeviceCard) :
    deviceCardWords d = d.name :: (deviceCardWords d).tail := by
  cases d <;> rfl

private theorem devCard_model {c : ModelCard} (h : c.printable = true) :
    devCard ([' '].intercalate (modelCardWords c)) = .ok (.inl c) := by
  rw [devCard, words_line (isWord_modelCardWords h),
    show modelCardWords c = ".model".toList :: (modelCardWords c).tail from rfl]
  simp only [ite_eq_left (by decide : lower ".model".toList = ".model".toList),
    modelCard_modelCardWords h]
  rfl

private theorem devCard_device {d : DeviceCard} (h : d.printable = true) :
    devCard ([' '].intercalate (deviceCardWords d)) = .ok (.inr d) := by
  rw [devCard, words_line (isWord_deviceCardWords h), deviceCardWords_eq]
  have hne : ¬lower d.name = ".model".toList := fun he => by
    have h' := headD_toLower_of_lower_eq he (by decide)
    rcases DeviceCard.head_of_printable h with hd | hd <;> exact absurd (hd ▸ h') (by decide)
  simp only [ite_eq_right hne, deviceCard_deviceCardWords h]
  rfl

private theorem devCards_printed {ms : List ModelCard} {ds : List DeviceCard}
    (hm : ∀ c ∈ ms, c.printable = true) (hd : ∀ d ∈ ds, d.printable = true) :
    devCards ((ms.map modelCardWords ++ ds.map deviceCardWords).map ([' '].intercalate ·)) =
      .ok (ms, ds) := by
  induction ms with
  | nil =>
    simp only [List.map_nil, List.nil_append]
    induction ds with
    | nil => rfl
    | cons d ds ih =>
      rw [List.map_cons, List.map_cons, devCards, devCard_device (hd d List.mem_cons_self),
        ih fun e he => hd e (List.mem_cons_of_mem _ he)]
  | cons c ms ih =>
    rw [List.map_cons, List.cons_append, List.map_cons, devCards,
      devCard_model (hm c List.mem_cons_self), ih fun e he => hm e (List.mem_cons_of_mem _ he)]

/-! #### Separating the lines -/

/-- A line that is neither `.end`, `.subckt` nor `.ends`, and is (`dev = true`) or is not a
model or device line. -/
@[expose] def PlainLine (dev : Bool) (l : List Char) : Prop :=
  isEndLine l = false ∧ startsWith ".subckt".toList l = false ∧
    startsWith ".ends".toList l = false ∧ isDevLine l = dev

private theorem splitDev_append (dev : Bool) : ∀ {A : List (List Char)} (B : List (List Char)),
    (∀ l ∈ A, PlainLine dev l) →
      splitDev false (A ++ B) =
        if dev then (A ++ (splitDev false B).1, (splitDev false B).2)
        else ((splitDev false B).1, A ++ (splitDev false B).2)
  | [], _, _ => by cases dev <;> rfl
  | l :: A, B, h => by
    obtain ⟨h1, h2, h3, h4⟩ := h l List.mem_cons_self
    have ih := splitDev_append dev B fun m hm => h m (List.mem_cons_of_mem _ hm)
    cases dev <;> simp only [List.cons_append, splitDev, h1, h2, h3, h4, Bool.false_eq_true,
      ↓reduceIte, Bool.not_false, Bool.and_self, Bool.and_false, ih]

private theorem plainLine_of_words {ws : List (List Char)} (hw : ∀ w ∈ ws, IsWord w)
    {w : List Char} {rest : List (List Char)} (hws : ws = w :: rest) {dev : Bool}
    (h1 : (lower w == ".end".toList) = false) (h2 : (lower w == ".subckt".toList) = false)
    (h3 : (lower w == ".ends".toList) = false) (h4 : isDevWord w = dev) :
    PlainLine dev ([' '].intercalate ws) := by
  subst hws
  simp only [PlainLine, isEndLine, startsWith, isDevLine, words_line hw, List.head?_cons,
    Option.map_some, Option.some_beq_some, h1, h2, h3, h4, and_self]

private theorem plainLine_of_ne_dot {ws : List (List Char)} (hw : ∀ w ∈ ws, IsWord w)
    {w : List Char} {rest : List (List Char)} (hws : ws = w :: rest) {dev : Bool}
    (hdot : (w.headD ' ').toLower ≠ '.') (h4 : isDevWord w = dev) :
    PlainLine dev ([' '].intercalate ws) := by
  have hne (v : List Char) (hv : v.headD ' ' = '.') (hv0 : v ≠ []) : (lower w == v) = false :=
    beq_eq_false_iff_ne.2 fun h => hdot ((headD_toLower_of_lower_eq h hv0).trans hv)
  exact plainLine_of_words hw hws (hne _ rfl (by decide)) (hne _ rfl (by decide))
    (hne _ rfl (by decide)) h4

private theorem plainLine_model {c : ModelCard} (h : c.printable = true) :
    PlainLine true ([' '].intercalate (modelCardWords c)) :=
  plainLine_of_words (isWord_modelCardWords h) rfl (by decide) (by decide) (by decide)
    (by decide)

private theorem plainLine_device {d : DeviceCard} (h : d.printable = true) :
    PlainLine true ([' '].intercalate (deviceCardWords d)) := by
  have hd := DeviceCard.head_of_printable h
  refine plainLine_of_ne_dot (isWord_deviceCardWords h) (deviceCardWords_eq d)
    (by rcases hd with h' | h' <;> rw [h'] <;> decide) ?_
  rcases hd with h' | h' <;>
    simp only [isDevWord, h', beq_self_eq_true, Bool.or_true, Bool.true_or]

private theorem plainLine_card {c : Card} (hc : c.Printable) :
    PlainLine false ([' '].intercalate (cardWords c)) := by
  cases c with
  | element name nodes v ac =>
    have hc' := hc
    obtain ⟨d, rest, rfl, -, har, hne, -⟩ := hc'
    have hne' : d.toLower ≠ '.' ∧ d.toLower ≠ 'd' ∧ d.toLower ≠ 'm' := by
      refine ⟨?_, ?_, ?_⟩ <;> rintro h <;> exact (har ▸ hne) (h ▸ by decide)
    exact plainLine_of_ne_dot (isWord_cardWords hc) rfl hne'.1 (by simp [isDevWord, lower, hne'])
  | probeV _ _ | probeI _ =>
    exact plainLine_of_words (isWord_cardWords hc) rfl (by decide) (by decide) (by decide)
      (by decide)

/-! #### The lines of the printed text -/

private theorem lines_head_flatMap (T : List (List Char)) (hT : ∀ w ∈ T, IsWord w)
    (X : List (List (List Char))) (hX : ∀ ws ∈ X, ∀ w ∈ ws, IsWord w) (R : List Char) :
    lines (line T ++ X.flatMap line ++ R) =
      [' '].intercalate T :: (X.map ([' '].intercalate ·) ++ lines R) := by
  have h : line T ++ X.flatMap line ++ R =
      (([' '].intercalate T :: X.map ([' '].intercalate ·)).flatMap (· ++ ['\n'])) ++ R := by
    simp only [line, List.flatMap_cons, List.flatMap_map, List.append_assoc]
    rfl
  rw [h, lines_flatMap]
  · rfl
  · simpa only [List.mem_cons, List.mem_map, forall_eq_or_imp, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂] using
      ⟨newline_not_mem_line hT, fun ws hws => newline_not_mem_line (hX ws hws)⟩

/-- The linear lines of the printed text, after the title. -/
private def linText (L : ParsedNetlist) : List Char :=
  (toCards L).flatMap (fun c => line (cardWords c)) ++ line [".end".toList]

private theorem title_words : ∀ w ∈ [".title".toList, "netlist".toList], IsWord w := by
  simpa using ⟨isWord_lit (by decide) (by decide), isWord_lit (by decide) (by decide)⟩

private theorem lines_print (L : ParsedNetlist) :
    (lines (print L).toList).tail = lines (linText L) := by
  have h := lines_head_flatMap _ title_words [] (by simp) (linText L)
  simpa [print, printCards, linText, List.append_assoc] using congrArg List.tail h

private theorem lines_linText {L : ParsedNetlist} (hL : L.isPrintable = true) :
    lines (linText L) = (toCards L).map (fun c => [' '].intercalate (cardWords c)) ++
      [' '].intercalate [".end".toList] :: [[]] := by
  have he : linText L =
      (((toCards L).map fun c => [' '].intercalate (cardWords c)) ++
        [[' '].intercalate [".end".toList]]).flatMap (· ++ ['\n']) ++ [] := by
    simp [linText, line, List.flatMap_map]
  rw [he, lines_flatMap]
  · simp [lines, splitBy]
  · simpa only [List.mem_append, List.mem_map, List.mem_singleton, or_imp, forall_and,
      forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, forall_eq] using
      ⟨fun c hc => newline_not_mem_line (isWord_cardWords (toCards_printable hL c hc)),
        newline_not_mem_line (List.forall_mem_singleton.2 (isWord_lit (by decide) (by decide)))⟩

private theorem splitDev_linText {L : ParsedNetlist} (hL : L.isPrintable = true) :
    splitDev false (lines (linText L)) = ([], lines (linText L)) := by
  rw [lines_linText hL, splitDev_append false]
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [splitDev, ite_eq_left (by decide)]
  · simpa only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] using
      fun c hc => plainLine_card (toCards_printable hL c hc)

/-- **The round trip**: the reader with devices reads back the text that `printDevices` writes
for a netlist in the printable normal form. -/
theorem parseDevices_printDevices {P : ParsedDeviceNetlist} (h : P.isPrintable = true) :
    parseDevices (printDevices P) = .ok P := by
  simp only [ParsedDeviceNetlist.isPrintable, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨hL, hm⟩, hd⟩, hc⟩ := h
  have hX : ∀ ws ∈ P.models.map modelCardWords ++ P.devices.map deviceCardWords,
      ∀ w ∈ ws, IsWord w := by
    simpa [List.mem_append, List.mem_map, or_imp, forall_and] using
      ⟨fun c hc' => isWord_modelCardWords (hm c hc'),
        fun d hd' => isWord_deviceCardWords (hd d hd')⟩
  have hdev : ∀ l ∈ (P.models.map modelCardWords ++ P.devices.map deviceCardWords).map
      ([' '].intercalate ·), PlainLine true l := by
    simpa [List.mem_map, List.mem_append, or_imp, forall_and] using
      ⟨fun c hc' => plainLine_model (hm c hc'), fun d hd' => plainLine_device (hd d hd')⟩
  have hlines : (lines (printDevices P).toList).tail =
      (P.models.map modelCardWords ++ P.devices.map deviceCardWords).map
        ([' '].intercalate ·) ++ lines (linText P.linear) := by
    rw [printDevices, String.toList_ofList, lines_head_flatMap _ title_words _ hX]
    rfl
  have hchk : checkDevices P.linear P.models P.devices = .ok () := by
    cases h' : checkDevices P.linear P.models P.devices <;> simp_all [Except.toBool]
  rw [parseDevices, hlines, splitDev_append true _ hdev, splitDev_linText hL]
  simp only [↓reduceIte, List.append_nil]
  rw [← lines_print]
  change readDevices (parse (print P.linear)) _ = _
  simp only [parse_print hL, readDevices, devCards_printed hm hd, hchk]

/-- **Agreement with the flat reader**: on a text none of whose lines after the title is a model
or device line, `.subckt` or `.ends` line, `parseDevices` reads the linear netlist that `parse`
reads, with no models and no devices. -/
theorem parseDevices_eq_parse (s : String)
    (h : ∀ l ∈ (lines s.toList).tail, PlainLine false l ∨ isEndLine l = true) :
    parseDevices s = (parse s).map fun L => ⟨L, [], []⟩ := by
  have hs : ∀ ls, (∀ l ∈ ls, PlainLine false l ∨ isEndLine l = true) →
      splitDev false ls = ([], ls) := by
    intro ls
    induction ls with
    | nil => intro _; rfl
    | cons l ls ih =>
      intro hl
      rcases hl l List.mem_cons_self with ⟨h1, h2, h3, h4⟩ | he
      · simp only [splitDev, h1, h2, h3, h4, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
          Bool.and_false, ih fun m hm => hl m (List.mem_cons_of_mem _ hm)]
      · simp only [splitDev, he, ↓reduceIte]
  rw [parseDevices, hs _ h]
  change readDevices (parse s) [] = _
  cases parse s <;> simp [readDevices, devCards, checkDevices, Except.map]

end RoundTrip

end Cslib.Electrical.Text
