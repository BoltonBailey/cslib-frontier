/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.CNF.LRATRat
public import CslibFrontier.Algorithms.WordRAM.ClauseCode
import CslibFrontier.Foundations.Data.List.Lookup

/-! # An LRAT checker for kernel reduction

`Cslib.Logic.PL.CNF.checkLRATRat` is the reference LRAT checker with RAT steps
[Cruz-Filipe et al.][CruzFilipeHeuleHuntKaufmannSchneiderKamp2017]. The kernel can evaluate it,
but it keeps its clause database and its trail of true literals in lists: looking up a hinted
clause searches the list of all clauses, and testing whether a literal is false searches the
trail. `Cslib.Logic.PL.CNF.checkLRATKernel` checks the same certificates with data the kernel
reduces quickly:

* the clause database is a binary trie keyed by the digits of the clause number in bijective
  base 2, least significant first (`Cslib.Logic.PL.CNF.ClauseTrie`), so that looking up, adding
  and deleting a clause take a number of reduction steps proportional to the number's length;
* the trail of a step is a bitmask, a natural number with the literal `(v, b)` at bit `2 v + b`,
  its word code (`Cslib.Algorithms.WordRAM.ClauseCode.litCode`). Testing a literal is
  `Nat.testBit`, a shift right and a conjunction, and setting it is a disjunction with a shifted
  `1`. The kernel evaluates these operations on numerals with GMP. Each step starts again from
  `0`, so no literal is ever unset.

The checker uses structural recursion only, and no `Array`. Looking up and deleting recurse on
the trie, and deleting stops at the first missing subtrie. Adding a clause may build the path to
its number, so it recurses on a bound on the number's length instead: the number itself.

As in `checkLRATFast`, the trail is indexed by literal rather than by variable: the reference
checker's trail holds both polarities of a variable when the added clause contains both, which
makes both literals false.

It checks RUP additions, empty-clause steps and deletions with the trie and the bitmask, and RAT
additions with the check `Cslib.Logic.PL.CNF.ratWith` of `checkLRATRat`, reading the trie and
visiting every clause it stores (`Cslib.Logic.PL.CNF.ClauseTrie.all`); within a RAT step the
trail is a list. It agrees with `checkLRATRat` on every formula and certificate
(`Cslib.Logic.PL.CNF.checkLRATKernel_eq_checkLRATRat`). Rewriting with that equation,
`Cslib.Logic.PL.CNF.not_satisfiable_of_checkLRATRat` and
`Cslib.Algorithms.Lean.DPLL.exists_checkLRATRat_iff` give its soundness and completeness. It
accepts every certificate of the RUP-only checker `Cslib.Logic.PL.CNF.checkLRUP`
(`Cslib.Logic.PL.CNF.checkLRATRat_of_checkLRUP`).

With PR steps, `Cslib.Logic.PL.CNF.checkLPRKernel` checks LPR certificates
[Tan et al.][TanHeuleMyreen2021] as `Cslib.Logic.PL.CNF.checkLPR` does
(`Cslib.Logic.PL.CNF.checkLPRKernel_eq_checkLPR`): a PR step runs the check
`Cslib.Logic.PL.CNF.prWith` on the trie, as a RAT step runs `ratWith`.

It is the checker for kernel reduction. In compiled and interpreted code the array-based
`Cslib.Logic.PL.CNF.checkLRATFast` is faster, by 4.8 to 6.5 times compiled on SATLIB-scale
certificates and by 1.8 to 4 times interpreted on `lrat_tauto`'s; in the kernel this checker is
the faster by far (0.67 s against 62.8 s on `lrat_tauto`'s chain of 80 implications). The
measurements are in the module docstring of `checkLRATFast`.

## Main definitions

* `Cslib.Logic.PL.CNF.ClauseTrie`: the clause database.
* `Cslib.Logic.PL.CNF.checkLRATKernel`: the checker.
* `Cslib.Logic.PL.CNF.checkLPRKernel`: the checker with PR steps.

## Main results

* `Cslib.Logic.PL.CNF.ClauseTrie.get_insert`, `Cslib.Logic.PL.CNF.ClauseTrie.get_erase`: reading
  the trie after storing or deleting a clause.
* `Cslib.Logic.PL.CNF.checkLRATKernel_eq_checkLRATRat`: the checker agrees with `checkLRATRat`.
* `Cslib.Logic.PL.CNF.checkLPRKernel_eq_checkLPR`: the checker with PR steps agrees with
  `checkLPR`.

## References

* [L. Cruz-Filipe, M. J. H. Heule, W. A. Hunt, Jr., M. Kaufmann and P. Schneider-Kamp,
  *Efficient Certified RAT Verification*][CruzFilipeHeuleHuntKaufmannSchneiderKamp2017]
* [Y. K. Tan, M. J. H. Heule and M. O. Myreen, *cake_lpr: Verified Propagation Redundancy
  Checking in CakeML*][TanHeuleMyreen2021]
-/

@[expose] public section

namespace Cslib.Logic.PL

open Std.Tactic.BVDecide (LRAT.IntAction)
open Cslib.Algorithms.WordRAM.ClauseCode (litCode)

namespace CNF

/-! ### The clause database -/

/-- **A clause database as a binary trie** keyed by clause number. The number `0` is stored at the
root, and the number `n + 1` in the subtrie `zero` if `n` is even and `one` if `n` is odd, under
the key `n / 2`. So a number is found by reading the digits `1` and `2` of its bijective base-2
numeral, least significant first, and the trie has a node for every number of its paths. An
absent subtrie is a `leaf`. -/
inductive ClauseTrie where
  /-- The empty trie. -/
  | leaf
  /-- The clause numbered `0`, if any, and the subtries of the numbers `n + 1` with `n` even and
  `n` odd. -/
  | node (val : Option (Clause ℕ)) (zero one : ClauseTrie)

namespace ClauseTrie

/-- The clause stored under the number `n`. The number is matched against `0` and `n + 1`, which
the kernel reduces faster than a test `n = 0`. -/
def get : ClauseTrie → ℕ → Option (Clause ℕ)
  | leaf, _ => none
  | node v _ _, 0 => v
  | node _ z o, n + 1 => if n % 2 = 0 then z.get (n / 2) else o.get (n / 2)

/-- Store `x` under the number `n`, which has at most `fuel` digits. The recursion is on `fuel`,
since the path to `n` may not exist yet. -/
def setAux (x : Option (Clause ℕ)) : ℕ → ClauseTrie → ℕ → ClauseTrie
  | _, leaf, 0 => node x leaf leaf
  | _, node _ z o, 0 => node x z o
  | 0, t, _ + 1 => t
  | fuel + 1, leaf, n + 1 =>
    if n % 2 = 0 then node none (setAux x fuel leaf (n / 2)) leaf
    else node none leaf (setAux x fuel leaf (n / 2))
  | fuel + 1, node v z o, n + 1 =>
    if n % 2 = 0 then node v (setAux x fuel z (n / 2)) o
    else node v z (setAux x fuel o (n / 2))
termination_by structural fuel => fuel

/-- Store `x` under the number `n`: `some c` adds the clause `c`, and `none` deletes it. -/
def insert (t : ClauseTrie) (n : ℕ) (x : Option (Clause ℕ)) : ClauseTrie := setAux x n t n

/-- The clause stored under `0`, and the two subtries, of a node or a `leaf`. -/
private def val : ClauseTrie → Option (Clause ℕ)
  | leaf => none
  | node v _ _ => v

private def zero : ClauseTrie → ClauseTrie
  | leaf => leaf
  | node _ z _ => z

private def one : ClauseTrie → ClauseTrie
  | leaf => leaf
  | node _ _ o => o

private theorem get_zero (t : ClauseTrie) : t.get 0 = t.val := by
  cases t <;> rfl

private theorem get_succ (t : ClauseTrie) (n : ℕ) :
    t.get (n + 1) = if n % 2 = 0 then t.zero.get (n / 2) else t.one.get (n / 2) := by
  cases t
  · simp only [zero, one]
    split_ifs <;> rfl
  · rfl

private theorem get_setAux (x : Option (Clause ℕ)) :
    ∀ (fuel : ℕ) (t : ClauseTrie) (n m : ℕ), n ≤ fuel →
      (setAux x fuel t n).get m = if m = n then x else t.get m := by
  -- storing under `0` replaces the root
  have h0 (fuel : ℕ) (t : ClauseTrie) (m : ℕ) :
      (setAux x fuel t 0).get m = if m = 0 then x else t.get m := by
    rw [show setAux x fuel t 0 = node x t.zero t.one by cases fuel <;> cases t <;> rfl]
    rcases m with _ | m
    · rfl
    · simp only [get, get_succ t m, Nat.add_one_ne_zero, ↓reduceIte]
  intro fuel
  induction fuel with
  | zero =>
    rintro t _ m hn
    exact Nat.le_zero.mp hn ▸ h0 0 t m
  | succ fuel ih =>
    rintro t (_ | n) m hn
    · exact h0 _ t m
    have hset : setAux x (fuel + 1) t (n + 1) =
        if n % 2 = 0 then node t.val (setAux x fuel t.zero (n / 2)) t.one
        else node t.val t.zero (setAux x fuel t.one (n / 2)) := by
      cases t <;> rfl
    rw [hset]
    rcases m with _ | m
    · simp only [Nat.zero_ne_add_one, ↓reduceIte, get_zero]
      split_ifs <;> rfl
    · rw [get_succ t m]
      split_ifs <;> simp only [get, ih _ (n / 2) _ (by omega)] <;> split_ifs <;>
        first | rfl | (exfalso; omega)

/-- **Reading a trie after storing `x` under `n`.** -/
theorem get_insert (t : ClauseTrie) (n : ℕ) (x : Option (Clause ℕ)) (m : ℕ) :
    (t.insert n x).get m = if m = n then x else t.get m :=
  get_setAux x n t n m le_rfl

/-- The trie of an association list of numbered clauses; an earlier entry shadows a later one with
the same number, as in `List.lookup`. -/
def ofList (l : List (ℕ × Clause ℕ)) : ClauseTrie :=
  l.foldr (fun e t => t.insert e.1 (some e.2)) leaf

/-- Reading the trie of an association list is looking the number up in the list. -/
theorem get_ofList (l : List (ℕ × Clause ℕ)) (n : ℕ) : (ofList l).get n = l.lookup n := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    simp only [ofList, List.foldr_cons] at ih ⊢
    rw [get_insert, ih, List.lookup_cons_eq_ite]

/-- Delete the clause numbered `n`, following the path of `insert`. The recursion is on the trie,
and stops at a `leaf`, which holds no clause. -/
def erase : ClauseTrie → ℕ → ClauseTrie
  | leaf, _ => leaf
  | node _ z o, 0 => node none z o
  | node v z o, n + 1 =>
    if n % 2 = 0 then node v (z.erase (n / 2)) o else node v z (o.erase (n / 2))

/-- **Reading a trie after deleting the clause numbered `n`.** -/
theorem get_erase (t : ClauseTrie) (n m : ℕ) :
    (t.erase n).get m = if m = n then none else t.get m := by
  induction t generalizing n m with
  | leaf => simp only [erase, get, ite_self]
  | node v z o ihz iho =>
    rcases n with _ | n <;> rcases m with _ | m
    · rfl
    · rfl
    · simp only [erase, Nat.zero_ne_add_one, ↓reduceIte]
      split_ifs <;> rfl
    · simp only [erase, Nat.add_right_cancel_iff]
      split_ifs <;> simp only [get, ihz, iho] <;> split_ifs <;>
        first | rfl | (exfalso; omega)

/-- Delete the clauses with the given numbers. -/
def eraseAll (t : ClauseTrie) (ids : List ℕ) : ClauseTrie :=
  ids.foldl erase t

/-- Reading a trie after deleting the clauses with the given numbers. -/
theorem get_eraseAll (t : ClauseTrie) (ids : List ℕ) (n : ℕ) :
    (t.eraseAll ids).get n = if ids.contains n then none else t.get n := by
  induction ids generalizing t with
  | nil => simp [eraseAll]
  | cons i ids ih =>
    simp only [eraseAll, List.foldl_cons] at ih ⊢
    rw [ih, get_erase]
    by_cases h : n = i <;> simp [h]

/-- Whether `f n c` holds for every clause `c` stored under a number `n`. The numbers are rebuilt
from the path: the key `k` of the subtrie `zero` is the number `2 k + 1`, and of `one` the
number `2 k + 2`. -/
def all : ClauseTrie → (ℕ → Clause ℕ → Bool) → Bool
  | leaf, _ => true
  | node v z o, f =>
    v.all (f 0) && z.all (fun k c => f (2 * k + 1) c) && o.all (fun k c => f (2 * k + 2) c)

/-- **`all` tests every stored clause.** -/
theorem all_eq_true (t : ClauseTrie) (f : ℕ → Clause ℕ → Bool) :
    t.all f = true ↔ ∀ n c, t.get n = some c → f n c = true := by
  induction t generalizing f with
  | leaf => simp [all, get]
  | node v z o ihz iho =>
    simp only [all, Bool.and_eq_true, ihz, iho]
    constructor
    · rintro ⟨⟨hv, hz⟩, ho⟩ (_ | n) c hc
      · simp only [get] at hc
        simpa [hc] using hv
      · simp only [get] at hc
        split_ifs at hc with h
        · simpa [show 2 * (n / 2) + 1 = n + 1 by omega] using hz _ _ hc
        · simpa [show 2 * (n / 2) + 2 = n + 1 by omega] using ho _ _ hc
    · intro h
      refine ⟨⟨?_, fun k c hc => h _ _ ?_⟩, fun k c hc => h _ _ ?_⟩
      · cases hv : v with
        | none => rfl
        | some c => simpa using h 0 c (by simp [get, hv])
      · simpa [get, show (2 * k) % 2 = 0 by omega, show 2 * k / 2 = k by omega] using hc
      · simpa [get, show (2 * k + 1) % 2 = 1 by omega, show (2 * k + 1) / 2 = k by omega] using hc

end ClauseTrie

/-! ### Trails as bitmasks -/

/-- The bitmask with the literals of `ls` set, at their word codes. -/
def litMask (ls : List (Literal ℕ)) : ℕ :=
  ls.foldl (fun m l => m ||| 1 <<< litCode l) 0

private theorem testBit_or_litCode (m : ℕ) (l l' : Literal ℕ) :
    (m ||| 1 <<< litCode l).testBit (litCode l') = (m.testBit (litCode l') || decide (l' = l)) := by
  rw [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]
  congr 1
  exact decide_eq_decide.2 ((Cslib.Algorithms.WordRAM.ClauseCode.litCodeBy_injective
    (f := (id : ℕ → ℕ)) Function.injective_id).eq_iff.trans eq_comm)

/-- The bitmask of a list of literals has exactly their bits set. -/
theorem testBit_litMask (ls : List (Literal ℕ)) (l : Literal ℕ) :
    (litMask ls).testBit (litCode l) = decide (l ∈ ls) := by
  suffices ∀ m, (ls.foldl (fun m l => m ||| 1 <<< litCode l) m).testBit (litCode l) =
      (m.testBit (litCode l) || decide (l ∈ ls)) by
    rw [litMask, this, Nat.zero_testBit, Bool.false_or]
  induction ls with
  | nil => simp
  | cons l' ls ih =>
    intro m
    rw [List.foldl_cons, ih, testBit_or_litCode]
    by_cases h : l = l' <;> simp [h]

/-- **The residual of a clause** under the literals set in the bitmask `mask`, as
`Cslib.Logic.PL.Clause.residual` under a trail. -/
def residualMask (c : Clause ℕ) (mask : ℕ) : Clause.Residual :=
  match c.filter (fun l => !mask.testBit (litCode (Std.Internal.Sat.Literal.negate l))) with
  | [] => .empty
  | l :: ls => if ls.all (· == l) then .unit l else .other

private theorem residualMask_eq {mask : ℕ} {t : List (Literal ℕ)}
    (h : ∀ l, mask.testBit (litCode l) = decide (l ∈ t)) (c : Clause ℕ) :
    residualMask c mask = c.residual t := by
  unfold residualMask Clause.residual
  congr 2
  funext l
  simp [h]

/-- Unit propagation along hints, as `Cslib.Logic.PL.CNF.propagateHints`, reading the hinted
clauses from a trie and keeping the trail in a bitmask. -/
def propagateKernel (db : ClauseTrie) : ℕ → List ℕ → Bool
  | _, [] => false
  | mask, h :: hs =>
    match db.get h with
    | none => false
    | some c =>
      match residualMask c mask with
      | .empty => true
      | .unit l => propagateKernel db (mask ||| 1 <<< litCode l) hs
      | .other => false

/-- `propagateKernel` is `propagateWith` on the trie, with the trail read from the bitmask. -/
theorem propagateKernel_eq (db : ClauseTrie) (hs : List ℕ) :
    ∀ {mask : ℕ} {t : List (Literal ℕ)}, (∀ l, mask.testBit (litCode l) = decide (l ∈ t)) →
      propagateKernel db mask hs = propagateWith db.get t hs := by
  induction hs with
  | nil => intro _ _ _; rfl
  | cons h hs ih =>
    intro mask t hmask
    simp only [propagateKernel, propagateWith, residualMask_eq hmask]
    cases db.get h with
    | none => rfl
    | some c =>
      dsimp only
      cases c.residual t with
      | empty | other => rfl
      | unit l =>
        refine ih fun l' => ?_
        rw [testBit_or_litCode, hmask]
        by_cases hl : l' = l <;> simp [hl]

/-- The checker on a clause database, with PR steps if `lpr`. -/
def checkLRATKernelAux (lpr : Bool) : ClauseTrie → List LRAT.IntAction → Bool
  | _, [] => false
  | db, .addEmpty _ hints :: _ => propagateKernel db 0 hints.toList
  | db, .addRup id c hints :: rest =>
    match readWitness lpr (Clause.ofDIMACS c.toList) with
    | some (cl, w) =>
      prWith db.get db.all cl w hints.toList [] &&
        checkLRATKernelAux lpr (db.insert id (some cl)) rest
    | none =>
      propagateKernel db (litMask ((Clause.ofDIMACS c.toList).map Std.Internal.Sat.Literal.negate))
          hints.toList &&
        checkLRATKernelAux lpr (db.insert id (some (Clause.ofDIMACS c.toList))) rest
  | db, .addRat id c _ rup rat :: rest =>
    match readWitness lpr (Clause.ofDIMACS c.toList) with
    | some (cl, w) =>
      prWith db.get db.all cl w rup.toList (ratHintList rat) &&
        checkLRATKernelAux lpr (db.insert id (some cl)) rest
    | none =>
      ratWith db.get db.all (Clause.ofDIMACS c.toList) rup.toList (ratHintList rat) &&
        checkLRATKernelAux lpr (db.insert id (some (Clause.ofDIMACS c.toList))) rest
  | db, .del ids :: rest => checkLRATKernelAux lpr (db.eraseAll ids.toList) rest

/-- **The LRAT checker for kernel reduction**: it accepts exactly the certificates that
`CNF.checkLRATRat` accepts (`CNF.checkLRATKernel_eq_checkLRATRat`), RAT steps included, with the
clauses of `φ` numbered from `1`. Clauses are looked up in a binary trie keyed by number, and the
literals assumed true in a RUP step are the bits set in a natural number. It is for kernel
reduction (`decide`); compiled and interpreted code should use the faster `CNF.checkLRATFast`. -/
def checkLRATKernel (φ : CNF ℕ) (cert : Array LRAT.IntAction) : Bool :=
  checkLRATKernelAux false (ClauseTrie.ofList φ.lratDB) cert.toList

/-- **The LPR checker for kernel reduction**: it accepts exactly the certificates that
`CNF.checkLPR` accepts (`CNF.checkLPRKernel_eq_checkLPR`), on the trie and the bitmasks of
`CNF.checkLRATKernel`. -/
def checkLPRKernel (φ : CNF ℕ) (cert : Array LRAT.IntAction) : Bool :=
  checkLRATKernelAux true (ClauseTrie.ofList φ.lratDB) cert.toList

/-! ### Agreement with the reference checker -/

private theorem checkLRATKernelAux_eq (lpr : Bool) {db : ClauseTrie} {L : List (ℕ × Clause ℕ)}
    (hdb : ∀ n, db.get n = L.lookup n) (cert : List LRAT.IntAction) :
    checkLRATKernelAux lpr db cert = checkLRATRatAux lpr L cert := by
  induction cert generalizing db L with
  | nil => rfl
  | cons a cert ih =>
    have hp : propagateWith db.get = propagateHints L := by rw [funext hdb]; rfl
    have hins (id : ℕ) (cl : Clause ℕ) (n : ℕ) :
        (db.insert id (some cl)).get n = ((id, cl) :: L).lookup n := by
      rw [ClauseTrie.get_insert, hdb, List.lookup_cons_eq_ite]
    have hall : db.all = allLookup L := all_eq_of_forall_lookup (lookup := (L.lookup ·))
      (fun f => (ClauseTrie.all_eq_true db f).trans (by simp only [hdb]))
      (fun _ => allLookup_eq_true)
    cases a with
    | addEmpty _ hints =>
      simp only [checkLRATKernelAux, checkLRATRatAux, ← hp]
      exact propagateKernel_eq db hints.toList (by simp)
    | addRup id c hints =>
      simp only [checkLRATKernelAux, checkLRATRatAux]
      cases readWitness lpr (Clause.ofDIMACS c.toList) with
      | some p =>
        dsimp only
        rw [ih (hins _ _), show db.get = (L.lookup ·) from funext hdb, hall]
      | none =>
        dsimp only
        simp only [← hp, propagateKernel_eq db _ (testBit_litMask _)]
        exact congrArg _ (ih (hins _ _))
    | addRat id c _ rup rat =>
      simp only [checkLRATKernelAux, checkLRATRatAux]
      cases readWitness lpr (Clause.ofDIMACS c.toList) with
      | some p =>
        dsimp only
        rw [ih (hins _ _), show db.get = (L.lookup ·) from funext hdb, hall]
      | none =>
        dsimp only
        rw [ih (hins _ _), show db.get = (L.lookup ·) from funext hdb, hall]
    | del ids =>
      exact ih fun n => by rw [ClauseTrie.get_eraseAll, hdb, List.lookup_filter_not_contains]

/-- **The kernel checker agrees with the reference checker** on every formula and certificate. -/
theorem checkLRATKernel_eq_checkLRATRat (φ : CNF ℕ) (cert : Array LRAT.IntAction) :
    checkLRATKernel φ cert = checkLRATRat φ cert :=
  checkLRATKernelAux_eq false (ClauseTrie.get_ofList _) cert.toList

/-- **The kernel LPR checker agrees with the reference LPR checker** on every formula and
certificate. -/
theorem checkLPRKernel_eq_checkLPR (φ : CNF ℕ) (cert : Array LRAT.IntAction) :
    checkLPRKernel φ cert = checkLPR φ cert :=
  checkLRATKernelAux_eq true (ClauseTrie.get_ofList _) cert.toList

end CNF

end Cslib.Logic.PL
