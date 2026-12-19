/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game
public import CslibFrontier.Languages.Probabilistic.Basic

/-!
# Distinguishing-advantage notation

`Adv[G₀, G₁]` is the distinguishing advantage, as a nonnegative real number (`ℝ≥0`), between two
Boolean experiments `G₀` and `G₁`. Each argument is elaborated independently as a probabilistic
program `e : ProbComp Bool` (wrapped with `ProbComp.eval`) first, falling back to a discrete
Boolean distribution `g : PMF Bool` (`Game`). Just like `Pr[e]` and `$ᵗ α` in
`CslibFrontier.Languages.Probabilistic.Notation`, `Adv[G₀, G₁]` introduces no wrapper constant:
it elaborates directly to `Cslib.Crypto.Game.advantage`, so `game_trans`, `peel_binds`, and every
`Game` lemma apply without unfolding.

The notation is scoped to `Cslib.Crypto` (`open Cslib.Crypto` or `open scoped Cslib.Crypto`).

## Main definitions

* `Adv[G₀, G₁]`: scoped distinguishing-advantage notation elaborating to `Game.advantage`.
* `Cslib.Crypto.elabGameAdvantage`, `Cslib.Crypto.delabGameAdvantage`: elaborator and delaborator
  for `Adv[G₀, G₁]`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], Section 3.1.
-/

public section

namespace Cslib.Crypto

/-- `Adv[G₀, G₁]` is the distinguishing advantage (`ℝ≥0`) between Boolean experiments `G₀` and
`G₁`, where each side is either a program `ProbComp Bool` (evaluated with `ProbComp.eval`) or a
distribution `PMF Bool` (`Game`). -/
scoped syntax (name := gameAdvantage) "Adv[" term ", " term "]" : term

open Lean Elab Term in
/-- Elaborate one argument of `Adv[G₀, G₁]` as `Cslib.ProbComp.eval (g : ProbComp Bool)`,
falling back to `(g : Cslib.Crypto.Game)` (`PMF Bool`). -/
private meta def elabGameArg (g : Term) : TermElabM Expr := do
  let program ← Term.observing <| withoutErrToSorry <| elabTerm
    (← `(Cslib.ProbComp.eval ($g : Cslib.ProbComp Bool))) (some (mkConst ``Cslib.Crypto.Game))
  let .error programError _ := program | applyResult program
  let distribution ← Term.observing <| withoutErrToSorry <| elabTerm
    (← `(($g : Cslib.Crypto.Game))) (some (mkConst ``Cslib.Crypto.Game))
  let .error distributionError _ := distribution | applyResult distribution
  if (← programError.toMessageData.toString) == (← distributionError.toMessageData.toString) then
    return ← applyResult program
  throwErrorAt g "Each side of `Adv[G₀, G₁]` needs a Boolean experiment `ProbComp Bool` or \
    `PMF Bool`.\nAs a `ProbComp Bool`:{indentD programError.toMessageData}\
    \nAs a `PMF Bool`:{indentD distributionError.toMessageData}"

open Lean Elab Term in
/-- Elaborate `Adv[G₀, G₁]` to `Cslib.Crypto.Game.advantage`, elaborating each side independently
as `ProbComp Bool` first and falling back to `PMF Bool` (`Game`). -/
@[scoped term_elab gameAdvantage]
meta def elabGameAdvantage : TermElab := fun stx expectedType? => do
  let `(Adv[$g₀, $g₁]) := stx | throwUnsupportedSyntax
  let e₀ ← elabGameArg g₀
  let e₁ ← elabGameArg g₁
  ensureHasType expectedType? (mkApp2 (mkConst ``Cslib.Crypto.Game.advantage) e₀ e₁)

open Lean Meta PrettyPrinter Delaborator SubExpr in
/-- Print `Cslib.Crypto.Game.advantage` using `Adv[G₀, G₁]` notation, unwrapping `ProbComp.eval`
on either argument. -/
@[scoped delab app.Cslib.Crypto.Game.advantage]
meta def delabGameAdvantage : Delab := whenPPOption getPPNotation do
  let e ← getExpr
  guard <| e.isAppOfArity ``Cslib.Crypto.Game.advantage 2
  let g₀ ← withNaryArg 0 do
    if (← getExpr).isAppOfArity ``Cslib.ProbComp.eval 2 then
      withAppArg delab
    else
      delab
  let g₁ ← withNaryArg 1 do
    if (← getExpr).isAppOfArity ``Cslib.ProbComp.eval 2 then
      withAppArg delab
    else
      delab
  `(Adv[$g₀, $g₁])

end Cslib.Crypto
