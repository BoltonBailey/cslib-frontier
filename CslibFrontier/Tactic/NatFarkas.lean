/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Tactic.NatFarkas.Core
public meta import Lean.Elab.Tactic

/-!
# Reflected Pure-`ℕ` Farkas Linear Arithmetic and `Fits` Tactic

`nat_farkas` proves pure-`ℕ` linear inequalities, equalities, disequalities, contradictions, and
`Cslib.WordRAM.Fits` word-size bounds using a rational Phase-I Simplex solver to synthesize a
nonnegative Farkas witness `(s, w₁, …, wₖ)` and emitting a tiny `rfl`-checked certificate against
`Cslib.Tactic.NatFarkas.prove_le`, `prove_fits`, or `prove_false`.

Compared with `omega` (which lowers `ℕ` goals into `Int.Linear` certificates with case splits on
truncated subtraction), `nat_farkas` avoids `Int.Linear` proof bloat in large Word-RAM symbolic
execution proofs while harvesting natural-number dominance facts (`Nat.sub_le`, `le_tsub_add`,
`Nat.sub_add_cancel`, `Nat.div_le_self`, `Nat.mul_div_le`, `Nat.mod_le`, `Nat.shiftRight_le`,
`Nat.and_le_left`, `Nat.and_le_right`, `Nat.two_pow_pos`, `Fin.isLt`) and direct `Fits.of_le`
peels automatically.

Import this module privately (`import CslibFrontier.Tactic.NatFarkas`) in proof files so that
`Lean.Elab.Tactic` and the meta solver stay out of downstream public `.olean` interfaces.

## Main definitions

* `nat_farkas`: prove a pure-`ℕ` linear goal or `Cslib.WordRAM.Fits` bound via a reflected Farkas
  certificate (`nat_farkas [h₁, h₂]` supplies additional proof terms).
* `nat_farkas_disch`: compact discharger for `wram_exec` and `wram_simp` that tries `nat_farkas`
  first and falls back to `omega` only when needed.
-/

public meta section

namespace Cslib.Tactic.NatFarkas

open Lean Meta Elab Tactic

@[nospecialize]
private partial def foldRange {α : Type} (i n : Nat) (s : α) (f : Nat → α → α) : α :=
  if i < n then foldRange (i + 1) n (f i s) f else s

@[nospecialize]
private partial def findRange (i n : Nat) (f : Nat → Bool) : Option Nat :=
  if i < n then if f i then some i else findRange (i + 1) n f else none

@[nospecialize]
private partial def foldRangeM {α : Type} (i n : Nat) (s : α)
    (f : Nat → α → MetaM α) : MetaM α := do
  if i < n then foldRangeM (i + 1) n (← f i s) f else return s

private abbrev Q := Int × Nat

private def qNorm (n d : Int) : Q :=
  if d == 0 then (0, 1)
  else
    let (n, d) := if d < 0 then (-n, (-d).toNat) else (n, d.toNat)
    let g := Nat.gcd n.natAbs d
    if g == 0 then (0, 1) else (n / (g : Int), d / g)

private def qSub (a b : Q) : Q :=
  qNorm (a.1 * (b.2 : Int) - b.1 * (a.2 : Int)) ((a.2 : Int) * (b.2 : Int))

private def qMul (a b : Q) : Q :=
  qNorm (a.1 * b.1) ((a.2 : Int) * (b.2 : Int))

private def qDiv (a b : Q) : Q :=
  qNorm (a.1 * (b.2 : Int)) ((a.2 : Int) * b.1)

private partial def simplexLoop (dim nVars nCols : Nat) :
    Nat → Array (Array Q) → Array Nat → Option (Array (Array Q) × Array Nat)
  | 0, tab, basis => some (tab, basis)
  | iter + 1, tab, basis =>
    let objRow := tab[dim]!
    match findRange 0 nVars (fun c => objRow[c]!.1 < 0) with
    | none => some (tab, basis)
    | some enter =>
      let leave? := foldRange 0 dim (none : Option (Nat × Q)) fun r acc =>
        let rr := tab[r]!
        let a := rr[enter]!
        if a.1 > 0 then
          let ratio := qDiv rr[nVars]! a
          match acc with
          | none => some (r, ratio)
          | some (lr, br) =>
            let lt := ratio.1 * (br.2 : Int) < br.1 * (ratio.2 : Int)
            let eq := ratio.1 == br.1 && ratio.2 == br.2
            if lt || (eq && basis[r]! < basis[lr]!) then some (r, ratio) else acc
        else acc
      match leave? with
      | none => none
      | some (leave, _) =>
        let rawPiv := tab[leave]!
        let piv := rawPiv[enter]!
        let pivRow := foldRange 0 nCols rawPiv fun c r => r.set! c (qDiv r[c]! piv)
        let tab1 := tab.set! leave pivRow
        let tab2 := foldRange 0 (dim + 1) tab1 fun r t =>
          if r == leave then t
          else
            let row := t[r]!
            let fac := row[enter]!
            if fac.1 == 0 then t
            else t.set! r (foldRange 0 nCols row fun c rw =>
              rw.set! c (qSub rw[c]! (qMul fac pivRow[c]!)))
        simplexLoop dim nVars nCols iter tab2 (basis.set! leave enter)

private def solveFarkas (dim : Nat) (g : Array Int) (hs : Array (Array Int)) :
    Option (Nat × Array (Nat × Nat)) :=
  if (findRange 0 dim (fun j => g[j]! < 0)).isNone then some (1, #[])
  else
    let m := hs.size
    match findRange 0 m (fun i =>
      let hi := hs[i]!
      (findRange 0 dim (fun j => g[j]! + hi[j]! < 0)).isNone) with
    | some i => some (1, #[(i, 1)])
    | none =>
      if m == 0 then none
      else
        let nArt := foldRange 0 dim 0 fun j c => if g[j]! < 0 then c + 1 else c
        let nVars := m + dim + nArt
        let nCols := nVars + 1
        let zeroRow : Array Q := Array.replicate nCols (0, 1)
        let (tab0, basis0, _) := foldRange 0 dim
          (Array.replicate (dim + 1) zeroRow, Array.replicate dim 0, 0) fun j (tab, basis, art) =>
          if g[j]! ≥ 0 then
            let row := foldRange 0 m zeroRow fun i rw => rw.set! i (-(hs[i]!)[j]!, 1)
            let row := row.set! (m + j) (1, 1) |>.set! nVars (g[j]!, 1)
            (tab.set! j row, basis.set! j (m + j), art)
          else
            let row := foldRange 0 m zeroRow fun i rw => rw.set! i ((hs[i]!)[j]!, 1)
            let aCol := m + dim + art
            let row := row.set! (m + j) (-1, 1) |>.set! aCol (1, 1) |>.set! nVars (-g[j]!, 1)
            (tab.set! j row, basis.set! j aCol, art + 1)
        let obj0 := foldRange 0 nArt zeroRow fun k o => o.set! (m + dim + k) (1, 1)
        let obj := foldRange 0 dim obj0 fun j o =>
          if basis0[j]! ≥ m + dim then
            let rj := tab0[j]!
            foldRange 0 nCols o fun c o' => o'.set! c (qSub o'[c]! rj[c]!)
          else o
        match simplexLoop dim nVars nCols 120 (tab0.set! dim obj) basis0 with
        | none => none
        | some (tabF, basisF) =>
          if ((tabF[dim]!)[nVars]!).1 != 0 then none
          else
            let (wRat, lcmDen) := foldRange 0 dim ((#[] : Array (Nat × Q)), 1) fun r (wr, ld) =>
              let bv := basisF[r]!
              if bv < m then
                let val := (tabF[r]!)[nVars]!
                if val.1 > 0 then
                  let g := Nat.gcd ld val.2
                  (wr.push (bv, val), (ld / g) * val.2)
                else (wr, ld)
              else (wr, ld)
            let wNat := wRat.foldl (init := #[]) fun acc (idx, q) =>
              let w := q.1.toNat * (lcmDen / q.2)
              if w > 0 then acc.push (idx, w) else acc
            some (lcmDen, wNat)

private inductive LinAst where
  | const (n : Nat)
  | var (i : Nat)
  | add (a b : LinAst)
  | mulL (c : Nat) (a : LinAst)
  | mulR (a : LinAst) (c : Nat)

private instance : Inhabited LinAst := ⟨.const 0⟩

private def linSucc (e : LinAst) : LinAst := .add e (.const 1)

private def internAtom (ref : IO.Ref (Array Expr)) (e : Expr) : MetaM Nat := do
  let atoms ← ref.get
  match findRange 0 atoms.size (fun i => atoms[i]! == e) with
  | some i => return i
  | none =>
    ref.set (atoms.push e)
    return atoms.size

private partial def reflectNat (ref : IO.Ref (Array Expr)) (e : Expr) : MetaM LinAst := do
  let e := e.cleanupAnnotations
  if let some n := e.nat? then return .const n
  match e.getAppFnArgs with
  | (``Nat.zero, #[]) => return .const 0
  | (``Nat.succ, #[a]) => return linSucc (← reflectNat ref a)
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) | (``Nat.add, #[a, b]) =>
    return .add (← reflectNat ref a) (← reflectNat ref b)
  | (``HMul.hMul, #[_, _, _, _, a, b]) | (``Nat.mul, #[a, b]) =>
    if let some c := a.nat? then return .mulL c (← reflectNat ref b)
    if let some c := b.nat? then return .mulR (← reflectNat ref a) c
    return .var (← internAtom ref e)
  | _ =>
    if !e.hasFVar && !e.hasMVar then
      let ew ← whnf e
      if let some n := ew.nat? <|> ew.rawNatLit? then return .const n
    return .var (← internAtom ref e)

private partial def linExprToIntVec (dim : Nat) (e : LinAst) : Array Int :=
  let rec go (scale : Int) (e : LinAst) (v : Array Int) : Array Int :=
    match e with
    | .const n => v.set! 0 (v[0]! + scale * (n : Int))
    | .var i => if i + 1 < dim then v.set! (i + 1) (v[i + 1]! + scale) else v
    | .add a b => go scale b (go scale a v)
    | .mulL c a => go (scale * (c : Int)) a v
    | .mulR a c => go (scale * (c : Int)) a v
  go 1 e (Array.replicate dim (0 : Int))

private def mkLinExprExpr : LinAst → Expr
  | .const n => mkApp (.const ``LinExpr.const []) (mkNatLit n)
  | .var i => mkApp (.const ``LinExpr.var []) (mkNatLit i)
  | .add a b => mkApp2 (.const ``LinExpr.add []) (mkLinExprExpr a) (mkLinExprExpr b)
  | .mulL c a => mkApp2 (.const ``LinExpr.mulL []) (mkNatLit c) (mkLinExprExpr a)
  | .mulR a c => mkApp2 (.const ``LinExpr.mulR []) (mkLinExprExpr a) (mkNatLit c)

private def remapLinExpr (f : Nat → Nat) : LinAst → LinAst
  | .const n => .const n
  | .var i => .var (f i)
  | .add a b => .add (remapLinExpr f a) (remapLinExpr f b)
  | .mulL c a => .mulL c (remapLinExpr f a)
  | .mulR a c => .mulR (remapLinExpr f a) c

private def collectVars : LinAst → Array Nat → Array Nat
  | .const _, acc => acc
  | .var i, acc => if acc.contains i then acc else acc.push i
  | .add a b, acc => collectVars b (collectVars a acc)
  | .mulL _ a, acc => collectVars a acc
  | .mulR a _, acc => collectVars a acc

private abbrev NatHyp := LinAst × LinAst × Expr
private abbrev SubAtom := Expr × Expr × LinAst × LinAst × LinAst
private abbrev HarvestAcc := Array NatHyp × Array (Expr × Expr × Expr) × Array NatHyp

private def isNatType (ty : Expr) : Bool := ty.cleanupAnnotations.isConstOf ``Nat

private partial def harvestHyp (ref : IO.Ref (Array Expr)) (ty prf : Expr) (depth : Nat)
    (acc : HarvestAcc) : MetaM HarvestAcc := do
  if depth > 3 then return acc
  let (hyps, fits, nes) := acc
  match ty.cleanupAnnotations.getAppFnArgs with
  | (``And, #[p, q]) =>
    let acc1 ← harvestHyp ref p (mkApp3 (.const ``And.left []) p q prf) (depth + 1) acc
    harvestHyp ref q (mkApp3 (.const ``And.right []) p q prf) (depth + 1) acc1
  | (``LE.le, #[α, _, a, b]) =>
    if isNatType α then return (hyps.push (← reflectNat ref a, ← reflectNat ref b, prf), fits, nes)
    return acc
  | (``LT.lt, #[α, _, a, b]) =>
    if isNatType α then
      return (hyps.push (linSucc (← reflectNat ref a), ← reflectNat ref b, prf), fits, nes)
    return acc
  | (``GE.ge, #[α, _, a, b]) =>
    if isNatType α then return (hyps.push (← reflectNat ref b, ← reflectNat ref a, prf), fits, nes)
    return acc
  | (``GT.gt, #[α, _, a, b]) =>
    if isNatType α then
      return (hyps.push (linSucc (← reflectNat ref b), ← reflectNat ref a, prf), fits, nes)
    return acc
  | (``Eq, #[α, a, b]) =>
    if isNatType α then
      let la ← reflectNat ref a
      let lb ← reflectNat ref b
      let p1 ← mkAppM ``Nat.le_of_eq #[prf]
      let p2 ← mkAppM ``Nat.le_of_eq #[← mkEqSymm prf]
      return (hyps.push (la, lb, p1) |>.push (lb, la, p2), fits, nes)
    return acc
  | (``Ne, #[α, a, b]) =>
    if isNatType α then return (hyps, fits, nes.push (← reflectNat ref a, ← reflectNat ref b, prf))
    return acc
  | (``Not, #[p]) =>
    match p.cleanupAnnotations.getAppFnArgs with
    | (``Eq, #[α, a, b]) =>
      if isNatType α then
        return (hyps, fits, nes.push (← reflectNat ref a, ← reflectNat ref b, prf))
      return acc
    | (``LT.lt, #[α, _, a, b]) =>
      if isNatType α then
        return (hyps.push (← reflectNat ref b, ← reflectNat ref a,
          ← mkAppM ``Nat.le_of_not_lt #[prf]), fits, nes)
      return acc
    | (``LE.le, #[α, _, a, b]) =>
      if isNatType α then
        return (hyps.push (linSucc (← reflectNat ref b), ← reflectNat ref a,
          ← mkAppM ``Nat.lt_of_not_le #[prf]), fits, nes)
      return acc
    | _ => return acc
  | (``Cslib.WordRAM.Fits, #[w, v]) =>
    let pow2 ← mkAppM ``HPow.hPow #[mkNatLit 2, w]
    return (hyps.push (linSucc (← reflectNat ref v), ← reflectNat ref pow2, prf),
      fits.push (w, v, prf), nes)
  | _ => return acc

private def addOneAtomFact (ref : IO.Ref (Array Expr)) (a : Expr)
    (st : Array NatHyp × Array SubAtom) : MetaM (Array NatHyp × Array SubAtom) := do
  let (hyps, subs) := st
  let a := a.cleanupAnnotations
  if let .proj ``Fin 0 x := a then
    if let (``Fin, #[n]) := (← inferType x).cleanupAnnotations.getAppFnArgs then
      let la ← reflectNat ref a
      let ln ← reflectNat ref n
      return (hyps.push (linSucc la, ln, mkApp2 (.const ``Fin.isLt []) n x), subs)
  match a.getAppFnArgs with
  | (``HSub.hSub, #[_, _, _, _, x, y]) | (``Nat.sub, #[x, y]) =>
    let la ← reflectNat ref a; let lx ← reflectNat ref x; let ly ← reflectNat ref y
    let hLeSubAdd ← mkAppOptM ``le_tsub_add
      #[some (.const ``Nat []), none, none, none, none, some y, some x]
    return (hyps.push (la, lx, mkApp2 (.const ``Nat.sub_le []) x y)
      |>.push (lx, .add la ly, hLeSubAdd),
      subs.push (x, y, la, lx, ly))
  | (``HDiv.hDiv, #[_, _, _, _, x, y]) | (``Nat.div, #[x, y]) =>
    let la ← reflectNat ref a; let lx ← reflectNat ref x
    let hyps := hyps.push (la, lx, mkApp2 (.const ``Nat.div_le_self []) x y)
    if let some k := y.nat? then
      if k > 0 then
        return (hyps.push (.mulL k la, lx, mkApp2 (.const ``Nat.mul_div_le []) x y), subs)
    return (hyps, subs)
  | (``HMod.hMod, #[_, _, _, _, x, y]) | (``Nat.mod, #[x, y]) =>
    return (hyps.push (← reflectNat ref a, ← reflectNat ref x,
      mkApp2 (.const ``Nat.mod_le []) x y), subs)
  | (``HShiftRight.hShiftRight, #[_, _, _, _, x, y]) =>
    return (hyps.push (← reflectNat ref a, ← reflectNat ref x,
      mkApp2 (.const ``Nat.shiftRight_le []) x y), subs)
  | (``HAnd.hAnd, #[_, _, _, _, x, y]) =>
    let la ← reflectNat ref a; let lx ← reflectNat ref x; let ly ← reflectNat ref y
    return (hyps.push (la, lx, mkApp2 (.const ``Nat.and_le_left []) x y)
      |>.push (la, ly, mkApp2 (.const ``Nat.and_le_right []) x y), subs)
  | (``HPow.hPow, #[_, _, _, _, base, exp]) =>
    if base.nat? == some 2 then
      return (hyps.push (.const 1, ← reflectNat ref a, mkApp (.const ``Nat.two_pow_pos []) exp),
        subs)
    return st
  | (``Fin.val, #[n, x]) =>
    let la ← reflectNat ref a; let ln ← reflectNat ref n
    return (hyps.push (linSucc la, ln, mkApp2 (.const ``Fin.isLt []) n x), subs)
  | _ => return st

private def mkRflTrue : Expr :=
  mkApp2 (.const ``Eq.refl [1]) (.const ``Bool []) (.const ``Bool.true [])

private def buildLeCert (atoms : Array Expr) (hyps : Array NatHyp) (lhs rhs : LinAst) :
    MetaM (Option (Expr × Expr × Expr × Expr × Expr × Expr)) := do
  let dim := atoms.size + 1
  let lhsV := linExprToIntVec dim lhs
  let rhsV := linExprToIntVec dim rhs
  let g := foldRange 0 dim (Array.replicate dim (0 : Int)) fun j v => v.set! j (rhsV[j]! - lhsV[j]!)
  let hVecs := foldRange 0 hyps.size (Array.mkEmpty hyps.size) fun i acc =>
    let (hl, hr, _) := hyps[i]!
    let lv := linExprToIntVec dim hl
    let rv := linExprToIntVec dim hr
    acc.push (foldRange 0 dim (Array.replicate dim (0 : Int)) fun j v => v.set! j (lv[j]! - rv[j]!))
  let some (s, used) := solveFarkas dim g hVecs | return none
  let usedVars := used.foldl (init := collectVars rhs (collectVars lhs #[])) fun acc (i, _) =>
    let (hl, hr, _) := hyps[i]!
    collectVars hr (collectVars hl acc)
  let remap (old : Nat) : Nat := (usedVars.findIdx? (· == old)).getD 0
  let natTy := .const ``Nat []
  let linTy := .const ``LinExpr []
  let vsExpr := usedVars.foldr (init := mkApp (.const ``List.nil [0]) natTy) fun idx acc =>
    mkApp3 (.const ``List.cons [0]) natTy atoms[idx]! acc
  let lhsExpr := mkLinExprExpr (remapLinExpr remap lhs)
  let rhsExpr := mkLinExprExpr (remapLinExpr remap rhs)
  let prodLinTy := mkApp2 (.const ``Prod [0, 0]) linTy linTy
  let tripTy := mkApp2 (.const ``Prod [0, 0]) natTy prodLinTy
  let nilTrip := mkApp (.const ``List.nil [0]) tripTy
  let (hsExpr, hypPrf) ← used.foldrM (init := (nilTrip, .const ``True.intro []))
    fun (idx, w) (tailList, tailPrf) => do
      let (hl0, hr0, hProof) := hyps[idx]!
      let hl := mkLinExprExpr (remapLinExpr remap hl0)
      let hr := mkLinExprExpr (remapLinExpr remap hr0)
      let pA ← mkAppM ``LE.le #[mkApp2 (.const ``LinExpr.eval []) vsExpr hl,
        mkApp2 (.const ``LinExpr.eval []) vsExpr hr]
      let pB := mkApp2 (.const ``HypLe []) vsExpr tailList
      let prf := mkApp4 (.const ``And.intro []) pA pB hProof tailPrf
      let pair := mkApp4 (.const ``Prod.mk [0, 0]) linTy linTy hl hr
      let trip := mkApp4 (.const ``Prod.mk [0, 0]) natTy prodLinTy (mkNatLit w) pair
      return (mkApp3 (.const ``List.cons [0]) tripTy trip tailList, prf)
  return some (vsExpr, mkNatLit s, lhsExpr, rhsExpr, hsExpr, hypPrf)

private def mkProveLe (atoms : Array Expr) (hyps : Array NatHyp) (la lb : LinAst) :
    MetaM (Option Expr) := do
  let some (vsE, sE, lE, rE, hsE, hPrf) ← buildLeCert atoms hyps la lb | return none
  return some (mkAppN (.const ``prove_le []) #[vsE, sE, lE, rE, hsE, hPrf, mkRflTrue])

private def harvestAll (ref : IO.Ref (Array Expr)) (extra : Array Expr) :
    MetaM (Array NatHyp × Array (Expr × Expr × Expr)) := do
  let acc0 ← (← getLCtx).foldlM (init := ((#[], #[], #[]) : HarvestAcc)) fun acc d => do
    if d.isImplementationDetail then return acc
    let mut (hyps, fits, nes) := acc
    if let some val := d.value? then
      if isNatType (← instantiateMVars d.type) then
        let lv ← reflectNat ref d.toExpr
        let rv ← reflectNat ref (← instantiateMVars val)
        let rflLe := mkApp (.const ``Nat.le_refl []) d.toExpr
        hyps := hyps.push (lv, rv, rflLe) |>.push (rv, lv, rflLe)
    harvestHyp ref (← instantiateMVars d.type) d.toExpr 0 (hyps, fits, nes)
  let (hyps0, fits, nes) ← extra.foldlM (init := acc0) fun acc h => do
    harvestHyp ref (← instantiateMVars (← inferType h)) h 0 acc
  let (hyps1, subs, _) ← foldRangeM 0 2 (hyps0, (#[] : Array SubAtom), 0) fun _ (hs, ss, proc) => do
    let cur ← ref.get
    if proc >= cur.size then return (hs, ss, proc)
    let (hs', ss') ← foldRangeM proc cur.size (hs, ss) fun idx st => addOneAtomFact ref cur[idx]! st
    return (hs', ss', cur.size)
  if nes.isEmpty && subs.isEmpty then return (hyps1, fits)
  let atoms ← ref.get
  let (hypsF, _, _) ← foldRangeM 0 3
    (hyps1, Array.replicate nes.size false, Array.replicate subs.size false)
    fun _ (hs, neD, subD) => do
      let (hs, neD) ← foldRangeM 0 nes.size (hs, neD) fun i (hs, nd) => do
        if nd[i]! then return (hs, nd)
        let (la, lb, prf) := nes[i]!
        if let some hab ← mkProveLe atoms hs la lb then
          let hlt ← mkAppM ``Nat.lt_of_le_of_ne #[hab, prf]
          return (hs.push (linSucc la, lb, hlt), nd.set! i true)
        if let some hba ← mkProveLe atoms hs lb la then
          let hlt ← mkAppM ``Nat.lt_of_le_of_ne #[hba, ← mkAppM ``Ne.symm #[prf]]
          return (hs.push (linSucc lb, la, hlt), nd.set! i true)
        return (hs, nd)
      let (hs, subD) ← foldRangeM 0 subs.size (hs, subD) fun i (hs, sd) => do
        if sd[i]! then return (hs, sd)
        let (x, y, la, lx, ly) := subs[i]!
        if let some hba ← mkProveLe atoms hs ly lx then
          let hle ← mkAppM ``Nat.le_of_eq #[mkApp3 (.const ``Nat.sub_add_cancel []) x y hba]
          return (hs.push (.add la ly, lx, hle), sd.set! i true)
        return (hs, sd)
      return (hs, neD, subD)
  return (hypsF, fits)

private def mkFitsOfLe (w u v p hle : Expr) : Expr :=
  mkAppN (.const ``Cslib.WordRAM.Fits.of_le []) #[w, u, v, p, hle]

private partial def proveFitsExpr (extra : Array Expr) (w e : Expr) : MetaM (Option Expr) := do
  let e := e.cleanupAnnotations
  if e == w then return some (mkApp (.const ``Nat.lt_two_pow_self []) w)
  if e.nat? == some 0 then return some (mkApp (.const ``Nat.two_pow_pos []) w)
  match e.getAppFnArgs with
  | (``HSub.hSub, #[_, _, _, _, a, b]) | (``Nat.sub, #[a, b]) =>
    if let some p ← proveFitsExpr extra w a then
      return some (mkFitsOfLe w e a p (mkApp2 (.const ``Nat.sub_le []) a b))
  | (``HDiv.hDiv, #[_, _, _, _, a, b]) | (``Nat.div, #[a, b]) =>
    if let some p ← proveFitsExpr extra w a then
      return some (mkFitsOfLe w e a p (mkApp2 (.const ``Nat.div_le_self []) a b))
  | (``HMod.hMod, #[_, _, _, _, a, b]) | (``Nat.mod, #[a, b]) =>
    if let some p ← proveFitsExpr extra w a then
      return some (mkFitsOfLe w e a p (mkApp2 (.const ``Nat.mod_le []) a b))
  | (``HShiftRight.hShiftRight, #[_, _, _, _, a, b]) =>
    if let some p ← proveFitsExpr extra w a then
      return some (mkFitsOfLe w e a p (mkApp2 (.const ``Nat.shiftRight_le []) a b))
  | (``HAnd.hAnd, #[_, _, _, _, a, b]) =>
    if let some p ← proveFitsExpr extra w a then
      return some (mkFitsOfLe w e a p (mkApp2 (.const ``Nat.and_le_left []) a b))
    if let some p ← proveFitsExpr extra w b then
      return some (mkFitsOfLe w e b p (mkApp2 (.const ``Nat.and_le_right []) a b))
  | _ => pure ()
  let ref ← IO.mkRef (#[] : Array Expr)
  let lhs ← reflectNat ref e
  let (hyps, fits) ← harvestAll ref extra
  let found ← fits.foldlM (init := none) fun acc (fw, fv, fprf) => do
    if acc.isSome || fw != w then return acc
    let rhs ← reflectNat ref fv
    if let some (vsE, sE, lE, rE, hsE, hPrf) ← buildLeCert (← ref.get) hyps lhs rhs then
      let prf := mkAppN (.const ``prove_fits []) #[w, vsE, sE, lE, rE, hsE, fprf, hPrf, mkRflTrue]
      return some prf
    return none
  if found.isSome then return found
  let pow2 ← mkAppM ``HPow.hPow #[mkNatLit 2, w]
  let rhs ← reflectNat ref pow2
  mkProveLe (← ref.get) hyps (linSucc lhs) rhs

private def reflectPair (extra : Array Expr) (a b : Expr) :
    MetaM (Array Expr × Array NatHyp × LinAst × LinAst) := do
  let ref ← IO.mkRef (#[] : Array Expr)
  let la ← reflectNat ref a
  let lb ← reflectNat ref b
  let (hyps, _) ← harvestAll ref extra
  return (← ref.get, hyps, la, lb)

private def proveNe (extra : Array Expr) (g : MVarId) (a b : Expr) : MetaM Bool := do
  let (atoms, hyps, la, lb) ← reflectPair extra a b
  if let some p ← mkProveLe atoms hyps (linSucc la) lb then
    g.assign (← mkAppM ``Nat.ne_of_lt #[p]); return true
  if let some p ← mkProveLe atoms hyps (linSucc lb) la then
    g.assign (← mkAppM ``Nat.ne_of_gt #[p]); return true
  return false

private partial def proveNatGoal (extra : Array Expr) (g : MVarId) : MetaM Bool := g.withContext do
  let tgt := (← instantiateMVars (← g.getType)).cleanupAnnotations
  match tgt.getAppFnArgs with
  | (``Cslib.WordRAM.Fits, #[w, e]) =>
    if let some p ← proveFitsExpr extra w e then g.assign p; return true
    return false
  | (``LE.le, #[α, _, a, b]) =>
    if !isNatType α then return false
    let (atoms, hyps, la, lb) ← reflectPair extra a b
    if let some p ← mkProveLe atoms hyps la lb then g.assign p; return true
    return false
  | (``GE.ge, #[α, _, a, b]) =>
    if !isNatType α then return false
    let (atoms, hyps, la, lb) ← reflectPair extra a b
    if let some p ← mkProveLe atoms hyps lb la then g.assign p; return true
    return false
  | (``LT.lt, #[α, _, a, b]) =>
    if !isNatType α then return false
    let (atoms, hyps, la, lb) ← reflectPair extra a b
    if let some p ← mkProveLe atoms hyps (linSucc la) lb then g.assign p; return true
    return false
  | (``GT.gt, #[α, _, a, b]) =>
    if !isNatType α then return false
    let (atoms, hyps, la, lb) ← reflectPair extra a b
    if let some p ← mkProveLe atoms hyps (linSucc lb) la then g.assign p; return true
    return false
  | (``Eq, #[α, a, b]) =>
    if !isNatType α then return false
    let (atoms, hyps, la, lb) ← reflectPair extra a b
    if let some p1 ← mkProveLe atoms hyps la lb then
      if let some p2 ← mkProveLe atoms hyps lb la then
        g.assign (← mkAppM ``Nat.le_antisymm #[p1, p2]); return true
    return false
  | (``Ne, #[α, a, b]) =>
    if !isNatType α then return false
    proveNe extra g a b
  | (``Not, #[p]) =>
    match p.cleanupAnnotations.getAppFnArgs with
    | (``Eq, #[α, a, b]) =>
      if !isNatType α then return false
      proveNe extra g a b
    | (``LT.lt, #[α, _, a, b]) =>
      if !isNatType α then return false
      let (atoms, hyps, la, lb) ← reflectPair extra a b
      if let some p ← mkProveLe atoms hyps lb la then
        g.assign (← mkAppM ``Nat.not_lt_of_ge #[p]); return true
      return false
    | (``LE.le, #[α, _, a, b]) =>
      if !isNatType α then return false
      let (atoms, hyps, la, lb) ← reflectPair extra a b
      if let some p ← mkProveLe atoms hyps (linSucc lb) la then
        g.assign (← mkAppM ``Nat.not_le_of_gt #[p]); return true
      return false
    | _ => return false
  | (``False, #[]) =>
    let ref ← IO.mkRef (#[] : Array Expr)
    let (hyps, _) ← harvestAll ref extra
    if let some (vsE, sE, _, _, hsE, hPrf) ←
        buildLeCert (← ref.get) hyps (.const 1) (.const 0) then
      g.assign (mkAppN (.const ``prove_false []) #[vsE, sE, hsE, hPrf, mkRflTrue])
      return true
    (← getLCtx).foldlM (init := false) fun found d => do
      if found || d.isImplementationDetail then return found
      if let (``Not, #[inner]) := (← instantiateMVars d.type).cleanupAnnotations.getAppFnArgs then
        if let (``And, #[p, q]) := inner.cleanupAnnotations.getAppFnArgs then
          let mp ← mkFreshExprSyntheticOpaqueMVar p
          if ← proveNatGoal extra mp.mvarId! then
            let mq ← mkFreshExprSyntheticOpaqueMVar q
            if ← proveNatGoal extra mq.mvarId! then
              g.assign (mkApp d.toExpr (← mkAppM ``And.intro
                #[← instantiateMVars mp, ← instantiateMVars mq]))
              return true
      return false
  | _ => return false

/-- Reflected pure-`ℕ` Farkas linear arithmetic and `Cslib.WordRAM.Fits` closer avoiding
`Int.Linear` (`omega`) proof-term bloat. Pass extra hypotheses as `nat_farkas [h₁, h₂]`. -/
syntax (name := natFarkas) "nat_farkas" (" [" term,* "]")? : tactic

elab_rules : tactic
  | `(tactic| nat_farkas $[[$args,*]]?) => withMainContext do
    let extra ← ((args.map (·.getElems)).getD #[]).mapM fun t => elabTerm t none
    let g ← getMainGoal
    if ← proveNatGoal extra g then
      replaceMainGoal []
      return
    let tgt := (← instantiateMVars (← g.getType)).cleanupAnnotations
    if tgt.isAppOfArity ``Not 1 || tgt.isAppOfArity ``Ne 3 then
      let saved ← saveState
      let (_, g') ← g.intro1
      if ← proveNatGoal extra g' then
        replaceMainGoal []
        return
      saved.restore
    throwError "nat_farkas: could not prove goal{indentExpr tgt}"

/-- Compact discharger for `wram_exec` and `wram_simp`: tries reflected pure-`ℕ` `nat_farkas` first
and falls back to `omega` only when needed. -/
macro (name := natFarkasDisch) "nat_farkas_disch" : tactic =>
  `(tactic| first | nat_farkas | omega)

end Cslib.Tactic.NatFarkas

end
