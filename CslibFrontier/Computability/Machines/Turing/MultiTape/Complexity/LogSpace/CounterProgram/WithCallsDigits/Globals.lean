/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsDigits
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsForms
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength

/-!
# Digits with global registers set around them

A digit procedure (`Turing.CounterProgram.WithCalls.Digits.DigitProc`) may read values that are
computed from the global registers, such as the fields of a record whose number is in a global
register. `setBody` computes them into further global registers by a procedure `st`, asks the
digit procedure, and restores the global registers by a procedure `cl`. While the digit procedure
runs, the frame of `setBody` holds a single register, so the values cost global space only once,
whatever the depth of the calls below.

The procedures that set and restore the global registers are specified by `SetGlobals`. They are
built from straight-line statements: loads of global registers into local ones (`loadsStmt`),
iterations of an update of a local register (`iterStmt`), and stores of expressions into global
registers (`storesStmt`), which write the registers as `writes` does.

## Main definitions

* `Turing.CounterProgram.WithCalls.Digits.writes`: writes of a list of values to registers.
* `Turing.CounterProgram.WithCalls.Digits.SetGlobals`: a procedure that changes the global
  registers.
* `Turing.CounterProgram.WithCalls.Digits.setBody`: the digits with global registers set around
  them.
* `Turing.CounterProgram.WithCalls.Digits.loadsStmt`, `iterStmt`, `storesStmt`: straight-line
  statements, and `loadStoreBody`: loads followed by stores.

## Main results

* `Turing.CounterProgram.WithCalls.Digits.setBody_digitProc`: the digits at the set global
  registers.
* `Turing.CounterProgram.WithCalls.Digits.runs_loadsStmt`, `runs_iterStmt`, `runs_storesStmt`: the
  runs of the statements.
* `Turing.CounterProgram.WithCalls.Digits.loadStoreBody_setGlobals`: loads and stores set global
  registers.
* `Turing.CounterProgram.WithCalls.Digits.getD_writes_of_mem`,
  `Turing.CounterProgram.WithCalls.Digits.writes_zeros`: reading and undoing writes.
-/

public section

namespace Turing.CounterProgram.WithCalls.Digits

open Cslib.SignedDigitStream MultiTapeTM

attribute [-simp] List.getD_eq_getElem?_getD

/-! ### Writes of lists -/

/-- The registers `g` with the values of the list written to their registers, in order. -/
@[expose] def writes (g : List ℕ) : List (ℕ × ℕ) → List ℕ
  | [] => g
  | p :: l => writes (write g p.1 p.2) l

theorem getD_writes_of_not_mem {g : List ℕ} {j : ℕ} :
    ∀ {l : List (ℕ × ℕ)}, j ∉ l.map Prod.fst → (writes g l).getD j 0 = g.getD j 0
  | [], _ => rfl
  | p :: l, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    rw [writes, getD_writes_of_not_mem h.2, getD_write_ne h.1]

/-- The register `j` holds the value of the last write to it, if every write to it has the
value `v`. -/
private theorem getD_writes_of_forall {j v : ℕ} :
    ∀ {l : List (ℕ × ℕ)} {g : List ℕ}, j ∈ l.map Prod.fst → (∀ p ∈ l, p.1 = j → p.2 = v) →
      (writes g l).getD j 0 = v
  | [], _, h, _ => absurd h (by simp)
  | p :: l, g, hm, h => by
    rw [writes]
    by_cases hl : j ∈ l.map Prod.fst
    · exact getD_writes_of_forall hl fun q hq => h q (List.mem_cons_of_mem p hq)
    · have hp : p.1 = j := by
        simp only [List.map_cons, List.mem_cons] at hm
        exact hm.resolve_right hl |>.symm
      rw [getD_writes_of_not_mem hl, hp, getD_write_self, h p List.mem_cons_self hp]

/-- **Reading a write** of a list whose registers are distinct. -/
theorem getD_writes_of_mem {g : List ℕ} {l : List (ℕ × ℕ)} {j v : ℕ}
    (hnd : (l.map Prod.fst).Nodup) (h : (j, v) ∈ l) : (writes g l).getD j 0 = v :=
  getD_writes_of_forall (List.mem_map.2 ⟨_, h, rfl⟩) fun _ hp hpj =>
    congrArg Prod.snd (List.inj_on_of_nodup_map hnd hp h hpj)

theorem writes_write_comm {i v : ℕ} :
    ∀ {l : List (ℕ × ℕ)} {g : List ℕ}, i ∉ l.map Prod.fst →
      writes (write g i v) l = write (writes g l) i v
  | [], _, _ => rfl
  | p :: l, g, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    rw [writes, writes, write_comm _ h.1, writes_write_comm h.2]

theorem length_writes :
    ∀ {l : List (ℕ × ℕ)} {g : List ℕ}, (∀ p ∈ l, p.1 < g.length) → (writes g l).length = g.length
  | [], _, _ => rfl
  | p :: l, g, h => by
    have hp := h p List.mem_cons_self
    rw [writes, length_writes fun q hq => ?_, length_write]
    · omega
    · rw [length_write]
      have := h q (List.mem_cons_of_mem p hq)
      omega

theorem forall_mem_writes {p : ℕ → Prop} (h0 : p 0) :
    ∀ {l : List (ℕ × ℕ)} {g : List ℕ}, (∀ v ∈ g, p v) → (∀ q ∈ l, p q.2) → ∀ v ∈ writes g l, p v
  | [], _, hg, _ => hg
  | q :: l, _, hg, hl => forall_mem_writes h0 (l := l)
      (forall_mem_write hg h0 (hl q List.mem_cons_self)) fun q' hq' =>
        hl q' (List.mem_cons_of_mem q hq')

/-- **Restoring writes**: writes that put back the values of `g` into every register written
before restore `g`. -/
theorem writes_restore {g : List ℕ} {l l' : List (ℕ × ℕ)}
    (hlen' : ∀ p ∈ l', p.1 < g.length) (hsub : ∀ j ∈ l.map Prod.fst, j ∈ l'.map Prod.fst)
    (hv : ∀ q ∈ l', q.2 = g.getD q.1 0) : writes (writes g l) l' = g := by
  have hlen : ∀ p ∈ l, p.1 < g.length := fun p hp => by
    obtain ⟨q, hq, hqe⟩ := List.mem_map.1 (hsub p.1 (List.mem_map_of_mem hp))
    exact hqe ▸ hlen' q hq
  have hl : (writes g l).length = g.length := length_writes hlen
  refine List.ext_getElem (by rw [length_writes (fun p hp => hl ▸ hlen' p hp), hl])
    fun j h₁ h₂ => ?_
  rw [List.getElem_eq_getD 0, List.getElem_eq_getD 0]
  by_cases hj : j ∈ l'.map Prod.fst
  · exact getD_writes_of_forall hj fun q hq hqj => hqj ▸ hv q hq
  · rw [getD_writes_of_not_mem hj, getD_writes_of_not_mem fun h => hj (hsub j h)]

/-- **Undoing writes**: writing zeros to registers that held zeros restores them. -/
theorem writes_zeros {g : List ℕ} {l : List (ℕ × ℕ)}
    (h : ∀ p ∈ l, p.1 < g.length ∧ g.getD p.1 0 = 0) :
    writes (writes g l) (l.map fun p => (p.1, 0)) = g :=
  writes_restore (by simpa using fun p hp => (h p hp).1)
    (by simp [Function.comp_def]) (by simpa using fun p hp => ((h p hp).2).symm)

/-! ### Straight-line statements -/

/-- Load the global registers of the list into the local registers from `k` on. -/
@[expose] def loadsStmt (k : ℕ) : List ℕ → Stmt
  | [] => .skip
  | j :: l => .seq (.load k j) (loadsStmt (k + 1) l)

/-- Store the values of the expressions in the global registers, in order. -/
@[expose] def storesStmt : List (ℕ × Expr) → Stmt
  | [] => .skip
  | p :: l => .seq (.store p.1 p.2) (storesStmt l)

/-- Update local register `i` by the expression `f` as many times as the value of `b`, counting
in local register `c`. -/
@[expose] def iterStmt (i c : ℕ) (b f : Expr) : Stmt :=
  .forRange c b (.assign i f)

private theorem write_length (r : List ℕ) (v : ℕ) : write r r.length v = r ++ [v] := by
  induction r with
  | nil => rfl
  | cons a r ih => simp [write, ih]

variable {P : WithCalls} {w : List Bool} {W G : ℕ}

/-- **Loads** append the values of the global registers to the local registers. -/
theorem runs_loadsStmt {g : List ℕ} {V n : ℕ} (hg : width g ≤ G) :
    ∀ (l r : List ℕ), (∀ v ∈ r, v ≤ V) → (∀ j ∈ l, g.getD j 0 ≤ V) →
      (r.length + l.length) * (2 * (encNat V).length + 1) ≤ W →
      P.Runs w W G (loadsStmt r.length l) (g, r) n (g, r ++ l.map (g.getD · 0))
  | [], r, hr, _, hW => by
    simp only [loadsStmt, List.map_nil, List.append_nil]
    exact .skip ⟨hg, width_le_of_le hr (by simpa using hW)⟩
  | j :: l, r, hr, hl, hW => by
    have hr' : ∀ v ∈ r ++ [g.getD j 0], v ≤ V := by
      simp only [List.mem_append, List.mem_singleton]
      rintro v (hv | rfl)
      · exact hr v hv
      · exact hl j List.mem_cons_self
    have h₁ : P.Runs w W G (.load r.length j) (g, r) n (g, r ++ [g.getD j 0]) := by
      rw [← write_length]
      refine .load ⟨hg, width_le_of_le hr ?_⟩ ⟨hg, width_le_of_le (write_length r _ ▸ hr') ?_⟩
      · simp only [List.length_cons] at hW
        exact (Nat.mul_le_mul_right _ (show r.length ≤ r.length + (l.length + 1) by omega)).trans hW
      · rw [write_length, List.length_append, List.length_singleton]
        simp only [List.length_cons] at hW
        exact (Nat.mul_le_mul_right _
          (show r.length + 1 ≤ r.length + (l.length + 1) by omega)).trans hW
    have h₂ := runs_loadsStmt (n := n) hg l (r ++ [g.getD j 0]) hr'
      (fun j' hj' => hl j' (List.mem_cons_of_mem j hj')) (by
        rw [List.length_append, List.length_singleton]
        simp only [List.length_cons] at hW
        rwa [show r.length + 1 + l.length = r.length + (l.length + 1) by omega])
    rw [List.length_append, List.length_singleton] at h₂
    rw [loadsStmt]
    simpa using Runs.seq h₁ h₂

/-- **Stores** write the values of the expressions to the global registers, if the global
registers stay in a set `Base` of fitting ones. -/
theorem runs_storesStmt {Base : List ℕ → Prop} {r : List ℕ} {n : ℕ} (hr : width r ≤ W)
    (hG : ∀ g, Base g → width g ≤ G) :
    ∀ (l : List (ℕ × Expr)) (g : List ℕ), Base g →
      (∀ g, Base g → ∀ p ∈ l, Base (write g p.1 (p.2.eval r))) →
      P.Runs w W G (storesStmt l) (g, r) n (writes g (l.map fun p => (p.1, p.2.eval r)), r)
  | [], g, hg, _ => .skip ⟨hG g hg, hr⟩
  | p :: l, g, hg, hB => by
    have hB₁ := hB g hg p List.mem_cons_self
    exact .seq (.store ⟨hG g hg, hr⟩ ⟨hG _ hB₁, hr⟩)
      (runs_storesStmt hr hG l _ hB₁ fun g' hg' q hq => hB g' hg' q (List.mem_cons_of_mem p hq))

/-- **An iteration** of the update `φ` of local register `i`, as many times as the value `m` of
`b`, ends with `φ^[m]` of the start value in register `i` and `m` in the counter `c`. -/
theorem runs_iterStmt {i c : ℕ} {b f : Expr} {φ : ℕ → ℕ} {g r : List ℕ} {m n : ℕ}
    (hic : i ≠ c) (hi : i < r.length)
    (hb : ∀ k x, b.eval (write (write r c k) i x) = m)
    (hf : ∀ k x, f.eval (write (write r c k) i x) = φ x)
    (hfit₀ : Fits W G (g, r))
    (hfit : ∀ k ≤ m, ∀ k' ≤ m, Fits W G (g, write (write r c k) i (φ^[k'] (r.getD i 0)))) :
    P.Runs w W G (iterStmt i c b f) (g, r) n
      (g, write (write r c m) i (φ^[m] (r.getD i 0))) := by
  set x₀ := r.getD i 0
  let I : ℕ → List ℕ × List ℕ → Prop := fun k x =>
    k ≤ m ∧ x = (g, write (write r c k) i (φ^[k] x₀))
  have h₀ : write (write r c 0) i x₀ = write r c 0 := by
    rw [show x₀ = (write r c 0).getD i 0 from (getD_write_ne hic).symm,
      write_getD_self (by rw [length_write]; omega)]
  have ht : P.Triple w W G n (· = (g, r)) (iterStmt i c b f) (I m) := by
    refine Triple.forRange (fun g' r' h => ?_) (fun k x hx => ?_) fun k hk => ?_
    · cases h
      refine ⟨hfit₀, Nat.zero_le _, ?_⟩
      simp [h₀]
    · obtain ⟨hkm, rfl⟩ := hx
      exact ⟨hb k _, hfit k hkm k hkm⟩
    · refine Triple.assign fun g' r' ⟨⟨_, hI⟩, hc⟩ => ?_
      cases hI
      rw [hf, write_write, ← Function.iterate_succ_apply' φ k x₀]
      refine ⟨hfit k hk.le k hk.le, hfit k hk.le (k + 1) hk, ?_, hk, ?_⟩
      · rw [getD_write_ne (Ne.symm hic), getD_write_self]
      · rw [write_comm _ hic, write_write]
  obtain ⟨x, hr, -, hx⟩ := ht _ rfl
  exact hx ▸ hr

/-! ### Digits with global registers set around them -/

/-- `SetGlobals P w W G pl d Ok A B J n`: procedure `d`, started with the global registers
`A g` for `Ok g` with a place `j ≤ J` in the place register `pl` and no arguments, ends with the
global registers `B g` with `j` in `pl` and the value `0`, within the budget `n`. -/
@[expose] def SetGlobals (P : WithCalls) (w : List Bool) (W G pl d : ℕ) (Ok : List ℕ → Prop)
    (A B : List ℕ → List ℕ) (J n : ℕ) : Prop :=
  ∀ g, Ok g → ∀ j ≤ J, P.Triple w W G n (· = (write (A g) pl j, [])) (P.body d)
    fun y => y.1 = write (B g) pl j ∧ y.2.getD 0 0 = 0

/-! ### Loads and stores -/

/-- Load the global registers `ins` into the local registers, store the expressions of `l` over
them into global registers, and answer `0`. -/
@[expose] def loadStoreBody (ins : List ℕ) (l : List (ℕ × Expr)) : Stmt :=
  .seq (loadsStmt 0 ins) (.seq (storesStmt l) (.assign 0 (.const 0)))

/-- The writes of `loadStoreBody ins l` at the global registers `g`. -/
@[expose] def loadStoreWrites (ins : List ℕ) (l : List (ℕ × Expr)) (g : List ℕ) :
    List (ℕ × ℕ) :=
  l.map fun p => (p.1, p.2.eval (ins.map (g.getD · 0)))

/-- **Loads and stores** take the global registers `A g` to their writes by `loadStoreWrites`,
if the global registers have the length `L` and values at most `V` before and after. The local
registers hold the loaded values and then the answer `0`, so the local width needed is
`ins.length * (2 * (encNat V).length + 1)`, and at least `1`. -/
theorem loadStoreBody_setGlobals {st pl J n V L : ℕ} {ins : List ℕ} {l : List (ℕ × Expr)}
    {Ok : List ℕ → Prop} {A : List ℕ → List ℕ} (hb : P.body st = loadStoreBody ins l)
    (hOk : ∀ g, Ok g → (A g).length = L ∧ (∀ v ∈ A g, v ≤ V) ∧
      ∀ q ∈ loadStoreWrites ins l (A g), q.2 ≤ V)
    (hout : ∀ p ∈ l, p.1 < L) (hpl : pl < L) (hplI : pl ∉ ins) (hplO : pl ∉ l.map Prod.fst)
    (hJ : J ≤ V) (hG : L * (2 * (encNat V).length + 1) ≤ G)
    (hW : max (ins.length * (2 * (encNat V).length + 1)) 1 ≤ W) :
    SetGlobals P w W G pl st Ok A (fun g => writes (A g) (loadStoreWrites ins l (A g))) J n := by
  intro g hg j hj _ rfl
  have hW' := le_of_max_le_left hW
  rw [hb]
  obtain ⟨hL, hV, hq⟩ := hOk g hg
  set h := A g
  have hB0 : (write h pl j).length = L ∧ ∀ v ∈ write h pl j, v ≤ V :=
    ⟨by rw [length_write, hL]; omega, forall_mem_write hV (Nat.zero_le _) (hj.trans hJ)⟩
  have hfit : ∀ g' : List ℕ, g'.length = L ∧ (∀ v ∈ g', v ≤ V) → width g' ≤ G :=
    fun g' hg' => width_le_of_le hg'.2 (hg'.1 ▸ hG)
  have hloc : ins.map ((write h pl j).getD · 0) = ins.map (h.getD · 0) :=
    List.map_congr_left fun x hx => getD_write_ne fun e : x = pl => hplI (e ▸ hx)
  have hget : ∀ (g' : List ℕ), (∀ v ∈ g', v ≤ V) → ∀ x, g'.getD x 0 ≤ V := fun g' hg' x => by
    rw [List.getD_eq_getElem?_getD]
    cases hx : g'[x]? with
    | none => exact Nat.zero_le _
    | some v => exact hg' v (List.mem_of_getElem? hx)
  have r₁ := runs_loadsStmt (P := P) (w := w) (W := W) (n := n) (V := V) (hfit _ hB0) ins []
    (by simp) (fun x _ => hget _ hB0.2 x)
    (by simpa using hW')
  simp only [List.length_nil, List.nil_append, hloc] at r₁
  set r := ins.map (h.getD · 0)
  have hrV : ∀ v ∈ r, v ≤ V := by
    simp only [r, List.mem_map]
    rintro _ ⟨x, -, rfl⟩
    exact hget _ hV x
  have hWr : width r ≤ W :=
    width_le_of_le hrV (by simpa [r] using hW')
  have r₂ := runs_storesStmt (P := P) (w := w) (n := n) (W := W) (G := G)
    (Base := fun g' => g'.length = L ∧ ∀ v ∈ g', v ≤ V) hWr hfit l (write h pl j) hB0
    fun g' hg' p hp => by
      refine ⟨by rw [length_write, hg'.1]; have := hout p hp; omega,
        forall_mem_write hg'.2 (Nat.zero_le _) ?_⟩
      exact hq _ (List.mem_map.2 ⟨p, hp, rfl⟩)
  have hkeys : (l.map fun p => (p.1, p.2.eval r)).map Prod.fst = l.map Prod.fst := by
    simp [Function.comp_def]
  rw [writes_write_comm (hkeys ▸ hplO)] at r₂
  have hB1 : (writes h (loadStoreWrites ins l h)).length = L ∧
      ∀ v ∈ write (writes h (loadStoreWrites ins l h)) pl j, v ≤ V := by
    have hlen : (writes h (loadStoreWrites ins l h)).length = L := by
      rw [length_writes, hL]
      simp only [loadStoreWrites, List.mem_map]
      rintro _ ⟨p, hp, rfl⟩
      rw [hL]; exact hout p hp
    exact ⟨hlen, forall_mem_write (forall_mem_writes (p := (· ≤ V)) (Nat.zero_le _) hV hq)
      (Nat.zero_le _) (hj.trans hJ)⟩
  have hF : width (write (writes h (loadStoreWrites ins l h)) pl j) ≤ G :=
    hfit _ ⟨by rw [length_write, hB1.1]; omega, hB1.2⟩
  have hw0 : width (write r 0 0) ≤ W := by
    rcases r with _ | ⟨v, r⟩
    · exact le_of_max_le_right hW
    · rw [width_cons] at hWr
      rw [write, List.tail_cons, width_cons, show (encNat 0).length = 0 from rfl]
      omega
  exact ⟨_, .seq r₁ (.seq r₂ (.assign ⟨hF, hWr⟩ ⟨hF, hw0⟩)), rfl, by cases r <;> rfl⟩

/-- Set the global registers by the procedure `st`, ask the digit procedure `d`, and restore the
global registers by the procedure `cl`. -/
@[expose] def setBody (st d cl : ℕ) : Stmt :=
  .seq (.call 0 st []) <| .seq (.call 0 d []) (.call 1 cl [])

private theorem width_le_nine {v : ℕ} (hv : v ≤ 12) : width [v] ≤ 9 :=
  (width_le_of_le (N := 12) (by simpa using hv) le_rfl).trans
    (by rw [List.length_singleton, one_mul]; decide)

/-- **Digits at set global registers.** If the body at `self` is `setBody st d cl`, `st` takes
the global registers `g` to `F g`, `cl` takes them back, and `d` answers the digits `x` at the
global registers `F g`, then `self` answers the digits `x (F g)` at `g`. A waiting frame holds one
register with a value at most `12`. -/
theorem setBody_digitProc {self st d cl pl J D b n : ℕ} {Ok Ok' : List ℕ → Prop}
    {F : List ℕ → List ℕ} {x : List ℕ → ℕ → ℤ} (hb : P.body self = setBody st d cl)
    (hst : SetGlobals P w W G pl st Ok (fun g => g) F J n)
    (hcl : SetGlobals P w W G pl cl Ok F (fun g => g) J n)
    (hd : DigitProc P w W G pl d Ok' x J D b) (hOk : ∀ g, Ok g → Ok' (F g))
    (hx : ∀ g, Ok g → IsSignedStream (x (F g))) (hW : 18 ≤ W) :
    DigitProc P w W G pl self Ok (fun g => x (F g)) J D (max b n + 10) := by
  intro g hg t ht _ rfl
  rw [hb]
  obtain ⟨⟨g₁, r₁⟩, hr₁, hg₁, hv₁⟩ := hst g hg t ht _ rfl
  obtain ⟨⟨g₃, r₃⟩, hr₃, hg₃, hv₃⟩ := hcl g hg t ht _ rfl
  dsimp only at hg₁ hv₁ hg₃ hv₃
  subst hg₁ hg₃
  have hc := code_le (hx g hg t)
  set v := code (x (F g) t)
  have hw0 : width [0] ≤ 3 := by decide
  have hwv : width [v] ≤ 9 := width_le_nine hc
  have hwv0 : width [v, 0] ≤ 12 := by
    simp only [width_cons, width_nil] at hwv ⊢
    have : (encNat 0).length = 0 := rfl
    omega
  have hF₁ : width (write (F g) pl t) ≤ G := hr₁.fits_end.1
  have c₁ : P.Runs w W G (.call 0 st []) (write g pl t, []) (D * t + (max b n + 10))
      (write (F g) pl t, [0]) := by
    have := Runs.call (P := P) (w := w) (i := 0) (p := st) (args := []) (r := [])
      (n := D * t + (max b n + 10)) hr₁.fits_start hr₁
      (by rw [hv₁]; exact ⟨hF₁, by simpa [write] using hw0.trans (by omega)⟩) (by simp; omega)
    simpa [write, hv₁] using this
  have c₂ := hd.runs_call (g := F g) (r := [0]) (i := 0) (n := D * t + (max b n + 10)) (hOk g hg)
    ht (hw0.trans (by omega)) (by simpa [write] using hwv.trans (by omega))
    (by omega)
  simp only [write, List.tail_cons] at c₂
  have c₃ : P.Runs w W G (.call 1 cl []) (write (F g) pl t, [v])
      (D * t + (max b n + 10)) (write g pl t, [v, 0]) := by
    have := Runs.call (P := P) (w := w) (i := 1) (p := cl) (args := [])
      (r := [v]) (n := D * t + (max b n + 10)) ⟨hF₁, hwv.trans (by omega)⟩ hr₃
      (by rw [hv₃]; exact ⟨hr₃.fits_end.1, by simpa [write] using hwv0.trans (by omega)⟩)
      (by omega)
    simpa [write, hv₃] using this
  exact ⟨_, .seq c₁ (.seq c₂ c₃), rfl, rfl⟩

end Turing.CounterProgram.WithCalls.Digits
