/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Digital.BoolExpr

/-!
# Liberty `function` strings as Boolean expressions

Standard-cell libraries in the Liberty format give each output pin's logic as a `function`
attribute, a string such as `"(A0&!S) | (A1&S)"`. `Cslib.Digital.Liberty.parse pins s` reads such
a string into a `Cslib.Digital.BoolExpr` whose variable `k` is the pin `pins[k]`, so that a table
of cells can be written with the library's own strings and the expressions derived from them.

The grammar is a subset of the Liberty `function` attribute [Synopsys2007Liberty]
(Section 3.1.2, `function` Simple Attribute, Table 3-2, pp. 156-157): pin names, the constants `0`
and `1`, parentheses, and the operators of Table 3-2, by decreasing precedence:

* inversion `!x` (prefix) and `x'` (postfix);
* exclusive or `x ^ y`;
* conjunction `x & y`, `x * y`, or juxtaposition `x y` (the manual's `space` operator);
* disjunction `x | y` and `x + y` (`Cslib.Digital.BoolExpr.or`).

Binary operators associate to the left. A string that is not a whole expression, or that names a
pin outside `pins`, is rejected. Where this reader differs from the manual, or the manual leaves
the choice open:

* **Pin names** are nonempty runs of ASCII letters, digits and `_`. Bus and bundle members
  (`A[0]`) and the backslash-quoted names of the manual (`\"1A\"`, required there for a name that
  starts with a digit) are rejected; an unquoted name starting with a digit (`1A`) is accepted. A
  run of name characters is one token, so `0A` is a name, not `0` followed by `A`.
* **Constants first**: the tokens `0` and `1` are always the constants, even if `pins` contains
  `"0"` or `"1"` (the manual would quote such a pin name). A name listed twice in `pins` is the
  variable of its first position.
* **Whitespace**: spaces and tabs separate tokens; newlines and carriage returns are rejected.
  Conjunction by juxtaposition needs no space when the second operand starts with `!`, `(` or a
  name after a non-name token (`A!B`, `A(B)`, `(A)B`, `A'B`).
* **Inversions** may be repeated (`!!A`, `A''`) and separated from their operand by spaces
  (`! A`, `A '`).

The reader is the definition of what a string means here; it is not proved against a separate
semantics of the Liberty format, and no printer or round trip is given. What is proved is:

* it only ever produces expressions over the given pins
  (`Cslib.Digital.Liberty.varsLt_of_parse`: every variable is below `pins.length`), so the value
  of a parsed expression depends only on the values of the pins
  (`Cslib.Digital.BoolExpr.eval_congr_of_varsLt`);
* its fuel is enough (`Cslib.Digital.Liberty.disj_fuel`): from the fuel `parse` uses on, more fuel
  gives the same result, so `parse` never fails for lack of fuel.

The examples below check it on the forms of the manual, on the precedence and the associativity
of the binary operators, on the deviations above, and on rejected strings.

## Main definitions

* `Cslib.Digital.Liberty.parse`: the reader.

## Main results

* `Cslib.Digital.Liberty.varsLt_of_parse`: the variables of a parsed expression are pins.
* `Cslib.Digital.Liberty.disj_fuel`: the fuel of the reader is enough.

## References

* [Synopsys2007Liberty]: Synopsys, *Liberty Reference Manual*, Version 2007.03. The section, table
  and page numbers above were read in that document.

## Implementation notes

The reader is a lexer (`Cslib.Digital.Liberty.lexAux`) and a recursive-descent parser on fuel
(`Cslib.Digital.Liberty.atom` to `Cslib.Digital.Liberty.disjRest`), all exposed: clients evaluate
`parse` on concrete strings with `decide +kernel`, across modules, which needs every helper it
unfolds to be exposed.
-/

@[expose] public section

namespace Cslib.Digital.Liberty

/-- A token of a function string. -/
inductive Token where
  /-- A pin name. -/
  | name (s : List Char)
  /-- An operator or a parenthesis. -/
  | sym (c : Char)
  deriving DecidableEq, Repr

/-- Characters of pin names. -/
def isNameChar (c : Char) : Bool := c.isAlphanum || c == '_'

/-- The tokens of a string, with the characters of the name being read (reversed) in `cur`. -/
def lexAux : List Char → List Char → Option (List Token)
  | [], cur => some (if cur.isEmpty then [] else [.name cur.reverse])
  | c :: cs, cur =>
    if isNameChar c then lexAux cs (c :: cur)
    else
      let pre := if cur.isEmpty then [] else [Token.name cur.reverse]
      if c == ' ' || c == '\t' then (lexAux cs []).map (pre ++ ·)
      else if "!'^&*|+()".toList.contains c then (lexAux cs []).map (pre ++ .sym c :: ·)
      else none

/-- Whether a token can start an operand (for conjunction by juxtaposition). -/
def startsOperand : Token → Bool
  | .name _ => true
  | .sym c => c = '!' || c = '('

/-- Whether a token is an explicit conjunction (`&` or `*`). -/
def isAnd (t : Token) : Bool := t = .sym '&' || t = .sym '*'

/-- Postfix inversions `'` after an operand. -/
def postInv : BoolExpr → List Token → BoolExpr × List Token
  | e, [] => (e, [])
  | e, t :: ts => if t = .sym '\'' then postInv (.not e) ts else (e, t :: ts)

mutual

/-- An operand: a constant, a pin, `!x` or a parenthesized expression, with postfix `'`. -/
def atom (pins : List String) : ℕ → List Token → Option (BoolExpr × List Token)
  | 0, _ => none
  | _ + 1, [] => none
  | fuel + 1, t :: ts =>
    if t = .sym '!' then (atom pins fuel ts).map fun p => (.not p.1, p.2)
    else if t = .sym '(' then
      match disj pins fuel ts with
      | some (e, .sym ')' :: r) => some (postInv e r)
      | _ => none
    else
      match t with
      | .name s =>
        if s = ['0'] then some (postInv (.const false) ts)
        else if s = ['1'] then some (postInv (.const true) ts)
        else (pins.idxOf? (String.ofList s)).map fun k => postInv (.var k) ts
      | .sym _ => none

/-- Exclusive or of operands. -/
def xorRest (pins : List String) : ℕ → BoolExpr → List Token → Option (BoolExpr × List Token)
  | 0, _, _ => none
  | _ + 1, e, [] => some (e, [])
  | fuel + 1, e, t :: ts =>
    if t = .sym '^' then do
      let a ← atom pins fuel ts
      xorRest pins fuel (.xor e a.1) a.2
    else some (e, t :: ts)

/-- Conjunction of exclusive ors (explicit, or by juxtaposition). -/
def andRest (pins : List String) : ℕ → BoolExpr → List Token → Option (BoolExpr × List Token)
  | 0, _, _ => none
  | _ + 1, e, [] => some (e, [])
  | fuel + 1, e, t :: ts =>
    if isAnd t || startsOperand t then do
      let a ← atom pins fuel (if isAnd t then ts else t :: ts)
      let x ← xorRest pins fuel a.1 a.2
      andRest pins fuel (.and e x.1) x.2
    else some (e, t :: ts)

/-- Disjunction of conjunctions: an expression, followed by the remaining tokens. -/
def disj (pins : List String) : ℕ → List Token → Option (BoolExpr × List Token)
  | 0, _ => none
  | fuel + 1, ts => do
    let a ← atom pins fuel ts
    let x ← xorRest pins fuel a.1 a.2
    let c ← andRest pins fuel x.1 x.2
    disjRest pins fuel c.1 c.2

/-- The disjunctions after the first operand. -/
def disjRest (pins : List String) : ℕ → BoolExpr → List Token → Option (BoolExpr × List Token)
  | 0, _, _ => none
  | _ + 1, e, [] => some (e, [])
  | fuel + 1, e, t :: ts =>
    if t = .sym '|' || t = .sym '+' then do
      let a ← atom pins fuel ts
      let x ← xorRest pins fuel a.1 a.2
      let c ← andRest pins fuel x.1 x.2
      disjRest pins fuel (.or e c.1) c.2
    else some (e, t :: ts)

end

/-- **The expression of a Liberty function string** over the pins `pins` (variable `k` is
`pins[k]`), if the whole string is an expression; the fuel `2 * ts.length + 2` is enough
(`Cslib.Digital.Liberty.disj_fuel`). -/
def parse (pins : List String) (s : String) : Option BoolExpr :=
  match lexAux s.toList [] with
  | some ts =>
    match disj pins (2 * ts.length + 2) ts with
    | some (e, []) => some e
    | _ => none
  | none => none

/-! ### The variables of a parsed expression are pins -/

section Vars

variable {n : ℕ}

private theorem postInv_varsLt {e : BoolExpr} (he : e.varsLt n = true) (ts : List Token) :
    (postInv e ts).1.varsLt n = true := by
  induction ts generalizing e with
  | nil => exact he
  | cons t ts ih =>
    simp only [postInv]
    split_ifs
    · exact ih (by simpa [BoolExpr.varsLt] using he)
    · exact he

/-- The five parts of the parser keep the variables below `pins.length`. -/
private theorem parts_varsLt (pins : List String) : ∀ fuel : ℕ,
    (∀ ts p, atom pins fuel ts = some p → p.1.varsLt pins.length = true) ∧
    (∀ e ts p, e.varsLt pins.length = true → xorRest pins fuel e ts = some p →
      p.1.varsLt pins.length = true) ∧
    (∀ e ts p, e.varsLt pins.length = true → andRest pins fuel e ts = some p →
      p.1.varsLt pins.length = true) ∧
    (∀ ts p, disj pins fuel ts = some p → p.1.varsLt pins.length = true) ∧
    (∀ e ts p, e.varsLt pins.length = true → disjRest pins fuel e ts = some p →
      p.1.varsLt pins.length = true)
  | 0 => by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> simp_all [atom, xorRest, andRest, disj, disjRest]
  | fuel + 1 => by
    obtain ⟨ihA, ihX, ihN, ihD, ihR⟩ := parts_varsLt pins fuel
    refine ⟨fun ts p h => ?_, fun e ts p he h => ?_, fun e ts p he h => ?_, fun ts p h => ?_,
      fun e ts p he h => ?_⟩
    · rcases ts with _ | ⟨t, ts⟩
      · simp [atom] at h
      simp only [atom] at h
      split_ifs at h
      · obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 h
        exact ihA _ q hq
      · split at h <;> cases h
        exact postInv_varsLt (ihD _ _ ‹_›) _
      · rcases t with s | c
        swap
        · cases h
        simp only at h
        split_ifs at h
        · cases h
          exact postInv_varsLt rfl _
        · cases h
          exact postInv_varsLt rfl _
        · obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.1 h
          exact postInv_varsLt (by simpa [BoolExpr.varsLt] using
            (List.idxOf?_eq_some_iff.1 hk).1) _
    all_goals rcases ts with _ | ⟨t, ts⟩
    all_goals simp only [xorRest, andRest, disj, disjRest, Option.bind_eq_bind,
      Option.bind_eq_some_iff] at h
    all_goals try split_ifs at h
    all_goals try simp only [Option.bind_eq_some_iff] at h
    all_goals try
      simp only [Option.some.injEq] at h
      subst h
      exact he
    · obtain ⟨a, ha, h⟩ := h
      exact ihX _ _ _ (by simp only [BoolExpr.varsLt, he, ihA _ _ ha, Bool.and_self]) h
    all_goals first
      | obtain ⟨a, ha, x, hx, h⟩ := h
        exact ihN _ _ _ (by simp only [BoolExpr.varsLt, he, ihX _ _ _ (ihA _ _ ha) hx,
          Bool.and_self]) h
      | obtain ⟨a, ha, x, hx, c, hc, h⟩ := h
        first
          | exact ihR _ _ _ (ihN _ _ _ (ihX _ _ _ (ihA _ _ ha) hx) hc) h
          | exact ihR _ _ _ (by simp only [BoolExpr.or, BoolExpr.varsLt, he,
              ihN _ _ _ (ihX _ _ _ (ihA _ _ ha) hx) hc, Bool.and_self]) h

/-- **A parsed expression is over the pins**: every variable of `parse pins s` is below
`pins.length`. -/
theorem varsLt_of_parse {pins : List String} {s : String} {e : BoolExpr}
    (h : parse pins s = some e) : e.varsLt pins.length = true := by
  unfold parse at h
  split at h
  · split at h
    · next e₀ h₀ =>
      cases h
      exact (parts_varsLt pins _).2.2.2.1 _ _ h₀
    · cases h
  · cases h

end Vars

/-! ### The fuel of `parse` is enough -/

section Fuel

/-- Two binds agree, with results in `R`, when their first parts agree with values in `Q` and
the continuations agree on those values, with results in `R`. -/
private theorem link {α β : Type} {o o' : Option α} {f f' : α → Option β} {Q : α → Prop}
    {R : β → Prop} (ho : o' = o ∧ ∀ a ∈ o, Q a)
    (hf : ∀ a, Q a → f' a = f a ∧ ∀ p ∈ f a, R p) :
    o'.bind f' = o.bind f ∧ ∀ p ∈ o.bind f, R p := by
  rw [ho.1]
  cases o with
  | none => simp
  | some a => simpa using hf a (ho.2 a rfl)

private theorem mono_and {β : Type} {o o' : Option β} {R R' : β → Prop}
    (h : o' = o ∧ ∀ p ∈ o, R p) (hR : ∀ p, R p → R' p) : o' = o ∧ ∀ p ∈ o, R' p :=
  ⟨h.1, fun p hp => hR p (h.2 p hp)⟩

private theorem length_postInv (e : BoolExpr) (ts : List Token) :
    (postInv e ts).2.length ≤ ts.length := by
  induction ts generalizing e with
  | nil => simp [postInv]
  | cons t ts ih =>
    simp only [postInv]
    split_ifs
    · exact (ih _).trans (by simp)
    · simp

/-- From `fuel` on (when it covers the tokens), the parts of the parser give the same result
with more fuel `g`, and consume tokens (`atom` and `disj` at least one). -/
private def Stable (pins : List String) (fuel : ℕ) : Prop :=
  (∀ ts g, 2 * ts.length + 1 ≤ fuel → fuel ≤ g →
    atom pins g ts = atom pins fuel ts ∧ ∀ p ∈ atom pins fuel ts, p.2.length < ts.length) ∧
  (∀ e ts g, 2 * ts.length + 2 ≤ fuel → fuel ≤ g →
    xorRest pins g e ts = xorRest pins fuel e ts ∧
      ∀ p ∈ xorRest pins fuel e ts, p.2.length ≤ ts.length) ∧
  (∀ e ts g, 2 * ts.length + 2 ≤ fuel → fuel ≤ g →
    andRest pins g e ts = andRest pins fuel e ts ∧
      ∀ p ∈ andRest pins fuel e ts, p.2.length ≤ ts.length) ∧
  (∀ ts g, 2 * ts.length + 2 ≤ fuel → fuel ≤ g →
    disj pins g ts = disj pins fuel ts ∧ ∀ p ∈ disj pins fuel ts, p.2.length < ts.length) ∧
  (∀ e ts g, 2 * ts.length + 2 ≤ fuel → fuel ≤ g →
    disjRest pins g e ts = disjRest pins fuel e ts ∧
      ∀ p ∈ disjRest pins fuel e ts, p.2.length ≤ ts.length)

/-- The step of `Cslib.Digital.Liberty.stable` for `atom`. -/
private theorem atom_stable {pins : List String} {fuel g : ℕ} {ts : List Token}
    (ihA : ∀ ts g, 2 * ts.length + 1 ≤ fuel → fuel ≤ g →
      atom pins g ts = atom pins fuel ts ∧ ∀ p ∈ atom pins fuel ts, p.2.length < ts.length)
    (ihD : ∀ ts g, 2 * ts.length + 2 ≤ fuel → fuel ≤ g →
      disj pins g ts = disj pins fuel ts ∧ ∀ p ∈ disj pins fuel ts, p.2.length < ts.length)
    (hf : 2 * ts.length + 1 ≤ fuel + 1) (hg : fuel + 1 ≤ g + 1) :
    atom pins (g + 1) ts = atom pins (fuel + 1) ts ∧
      ∀ p ∈ atom pins (fuel + 1) ts, p.2.length < ts.length := by
  rcases ts with _ | ⟨t, ts⟩
  · simp [atom]
  simp only [List.length_cons] at hf
  have hA := ihA ts g (by omega) (by omega)
  simp only [atom]
  split_ifs
  · refine ⟨by rw [hA.1], fun p hp => ?_⟩
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 hp
    simpa using (hA.2 q hq).trans (Nat.lt_succ_self _)
  · have hD := ihD ts g (by omega) (by omega)
    rw [hD.1]
    refine ⟨rfl, fun p hp => ?_⟩
    split at hp <;> cases hp
    have := hD.2 _ ‹_›
    simp only [List.length_cons] at this ⊢
    have := length_postInv ‹BoolExpr› ‹List Token›
    omega
  · refine ⟨rfl, fun p hp => ?_⟩
    rcases t with s | c
    swap
    · cases hp
    simp only at hp
    split_ifs at hp
    all_goals first
      | (cases hp
         exact Nat.lt_succ_of_le (length_postInv _ _))
      | (obtain ⟨k, -, rfl⟩ := Option.map_eq_some_iff.1 hp
         exact Nat.lt_succ_of_le (length_postInv _ _))

private theorem stable (pins : List String) : ∀ fuel, Stable pins fuel
  | 0 => ⟨by omega, by omega, by omega, by omega, by omega⟩
  | fuel + 1 => by
    obtain ⟨ihA, ihX, ihN, ihD, ihR⟩ := stable pins fuel
    refine ⟨fun ts g hf hg => ?_, fun e ts g hf hg => ?_, fun e ts g hf hg => ?_,
      fun ts g hf hg => ?_, fun e ts g hf hg => ?_⟩
    all_goals obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    · exact atom_stable ihA ihD hf hg
    pick_goal 3
    · simp only [disj, Option.bind_eq_bind]
      exact link (ihA ts g (by omega) (by omega)) fun a (ha : a.2.length < ts.length) =>
        link (ihX _ a.2 g (by omega) (by omega)) fun x (hx : x.2.length ≤ a.2.length) =>
          link (ihN _ x.2 g (by omega) (by omega)) fun c (hc : c.2.length ≤ x.2.length) =>
            mono_and (ihR _ c.2 g (by omega) (by omega)) fun p (hp : p.2.length ≤ _) => by omega
    all_goals rcases ts with _ | ⟨t, ts⟩
    all_goals simp only [xorRest, andRest, disjRest, Option.bind_eq_bind, List.length_cons,
      List.length_nil] at hf ⊢
    all_goals try split_ifs
    all_goals first
      | exact ⟨rfl, by simp⟩
      | exact ⟨trivial, by simp⟩
      | exact link (ihA ts g (by omega) (by omega)) fun a (ha : a.2.length < ts.length) =>
          mono_and (ihX _ a.2 g (by omega) (by omega)) fun p (hp : p.2.length ≤ _) => by omega
      | exact link (ihA ts g (by omega) (by omega)) fun a (ha : a.2.length < ts.length) =>
          link (ihX _ a.2 g (by omega) (by omega)) fun x (hx : x.2.length ≤ a.2.length) =>
            mono_and (ihN _ x.2 g (by omega) (by omega)) fun p (hp : p.2.length ≤ _) => by omega
      | exact link (ihA (t :: ts) g
          (by simpa only [List.length_cons] using (by omega : 2 * (ts.length + 1) + 1 ≤ fuel))
          (by omega))
          fun a (ha : a.2.length < ts.length + 1) =>
          link (ihX _ a.2 g (by omega) (by omega)) fun x (hx : x.2.length ≤ a.2.length) =>
            mono_and (ihN _ x.2 g (by omega) (by omega)) fun p (hp : p.2.length ≤ _) => by omega
      | exact link (ihA ts g (by omega) (by omega)) fun a (ha : a.2.length < ts.length) =>
          link (ihX _ a.2 g (by omega) (by omega)) fun x (hx : x.2.length ≤ a.2.length) =>
            link (ihN _ x.2 g (by omega) (by omega)) fun c (hc : c.2.length ≤ x.2.length) =>
              mono_and (ihR _ c.2 g (by omega) (by omega)) fun p (hp : p.2.length ≤ _) => by omega

/-- **The fuel of the reader is enough**: from the fuel `2 * ts.length + 2` that `parse` gives
it on, more fuel gives `disj` the same result. So `parse` never fails for lack of fuel. -/
theorem disj_fuel {pins : List String} {ts : List Token} {fuel : ℕ}
    (h : 2 * ts.length + 2 ≤ fuel) : disj pins fuel ts = disj pins (2 * ts.length + 2) ts :=
  ((stable pins _).2.2.2.1 ts fuel le_rfl h).1

end Fuel

/-! ### Examples -/

private example : parse ["A0", "A1", "S"] "(A0&!S) | (A1&S)" =
    some (.or (.and (.var 0) (.not (.var 2))) (.and (.var 1) (.var 2))) := by decide +kernel

/-- Precedence: `^` binds tighter than `&`, which binds tighter than `|`; juxtaposition and
postfix `'` are conjunction and inversion. -/
private example : parse ["A", "B", "C"] "A B' + A^B C" =
    some (.or (.and (.var 0) (.not (.var 1))) (.and (.xor (.var 0) (.var 1)) (.var 2))) := by
  decide +kernel

/-- `^` on the right binds tighter than `&` and juxtaposition; `*` is conjunction; the constants
`0` and `1`. -/
private example :
    parse ["A", "B", "C"] "A & B ^ C" = some (.and (.var 0) (.xor (.var 1) (.var 2))) ∧
    parse ["A", "B", "C"] "A B^C" = some (.and (.var 0) (.xor (.var 1) (.var 2))) ∧
    parse ["A", "B"] "A * B" = some (.and (.var 0) (.var 1)) ∧
    parse ["A"] "A | 0 & 1" = some (.or (.var 0) (.and (.const false) (.const true))) := by
  decide +kernel

/-- Left associativity of `^`, `&` and `|`. -/
private example :
    parse ["A", "B", "C"] "A ^ B ^ C" = some (.xor (.xor (.var 0) (.var 1)) (.var 2)) ∧
    parse ["A", "B", "C"] "A & B & C" = some (.and (.and (.var 0) (.var 1)) (.var 2)) ∧
    parse ["A", "B", "C"] "A | B | C" = some (.or (.or (.var 0) (.var 1)) (.var 2)) := by
  decide +kernel

/-- Prefix and postfix inversion together, and postfix inversion of a group. -/
private example : parse ["A"] "!A'" = some (.not (.not (.var 0))) ∧
    parse ["A", "B"] "(A&B)'" = some (.not (.and (.var 0) (.var 1))) := by
  decide +kernel

/-- Rejected: an unknown pin, an unbalanced parenthesis, a trailing operator, the empty string,
a stray `)`, empty parentheses, a leading `'`, a doubled `&` and an illegal character. -/
private example : parse ["A"] "A&B" = none ∧ parse ["A"] "(A" = none ∧ parse ["A"] "A|" = none ∧
    parse ["A"] "" = none ∧ parse ["A"] "A)" = none ∧ parse ["A"] "()" = none ∧
    parse ["A"] "'A" = none ∧ parse ["A", "B"] "A&&B" = none ∧ parse ["A", "B"] "A@B" = none := by
  decide +kernel

/-- The three multiplexer forms of the manual (Section 3.1.2, p. 157): the same expression up to
the order of the conjuncts. -/
private example :
    parse ["A", "B", "S"] "A S + B S'" =
      some (.or (.and (.var 0) (.var 2)) (.and (.var 1) (.not (.var 2)))) ∧
    parse ["A", "B", "S"] "A & S | B & !S" =
      some (.or (.and (.var 0) (.var 2)) (.and (.var 1) (.not (.var 2)))) ∧
    parse ["A", "B", "S"] "(A * S) + (B * S')" =
      some (.or (.and (.var 0) (.var 2)) (.and (.var 1) (.not (.var 2)))) := by
  decide +kernel

/-- Inversion binds tighter than `^`; `*` and juxtaposition against `^` and `+`; left
associativity of `*`, `+` and juxtaposition; `_` in pin names. -/
private example :
    parse ["A", "B"] "!A ^ B'" = some (.xor (.not (.var 0)) (.not (.var 1))) ∧
    parse ["A", "B", "C"] "A * B ^ C + C" =
      some (.or (.and (.var 0) (.xor (.var 1) (.var 2))) (.var 2)) ∧
    parse ["A", "B", "C"] "A * B * C" = some (.and (.and (.var 0) (.var 1)) (.var 2)) ∧
    parse ["A", "B", "C"] "A + B + C" = some (.or (.or (.var 0) (.var 1)) (.var 2)) ∧
    parse ["A_1", "B", "C"] "A_1 B C" = some (.and (.and (.var 0) (.var 1)) (.var 2)) := by
  decide +kernel

/-- The deviations of the module documentation: `0` and `1` are constants even when they are
pins; a repeated pin is its first position; an unquoted name may start with a digit; bus members
are rejected; juxtaposition without a space, and with a tab; newlines are rejected; repeated and
spaced inversions. -/
private example :
    parse ["0"] "0" = some (.const false) ∧ parse ["1"] "1" = some (.const true) ∧
    parse ["A", "A"] "A" = some (.var 0) ∧ parse ["1A"] "1A" = some (.var 0) ∧
    parse ["A"] "0A" = none ∧ parse ["A[0]"] "A[0]" = none ∧
    parse ["A", "B"] "A!B" = some (.and (.var 0) (.not (.var 1))) ∧
    parse ["A", "B"] "(A)(B)" = some (.and (.var 0) (.var 1)) ∧
    parse ["A", "B"] "A\tB" = some (.and (.var 0) (.var 1)) ∧ parse ["A", "B"] "A\nB" = none ∧
    parse ["A"] "!!A" = some (.not (.not (.var 0))) ∧
    parse ["A"] "! A '" = some (.not (.not (.var 0))) := by
  decide +kernel

/-- A three-input exclusive or in sum-of-products form has the truth table of `A ^ B ^ C`
(variables `0 1 2`, bit `a` of the word is the value for the assignment `a`). -/
private example :
    ((parse ["A", "B", "C"] "(A&!B&!C) | (!A&B&!C) | (!A&!B&C) | (A&B&C)").map
        (BoolExpr.evalWord 8 (Netlist.varWord 3))) =
      some ((BoolExpr.xor (.xor (.var 0) (.var 1)) (.var 2)).evalWord 8 (Netlist.varWord 3)) := by
  decide +kernel

end Cslib.Digital.Liberty
