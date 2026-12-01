/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.LinearAlgebra.SparseLDLCertificate

/-!
# Checking sparse certificates by row ranges

The kernel keeps every term it reduces while it checks one declaration, so the memory of a
`decide +kernel` proof of `Cslib.LinearAlgebra.SparseLyapunovCert.check` grows with the size of
the certificate. This module splits the check into a cheap head, of shapes and lengths, and a
check of the `k` rows from row `a` on, so that each declaration checks a limited range of output
rows.

This limits the rows that one declaration checks, not, in general, what it reads or computes. A
range check reaches its rows by `List.drop`, and the kernel reduces lazily, so the rows before
`a` of the recomputed Lyapunov residual are skipped without being multiplied out. But every range
still depends on data outside it:

* `sparseResidual` scales by the lcm of the denominators of all of `A`, `Aᵀ` and `P`
  (`sparseLyapunovScale`), so each range computes these scales from the whole input;
* the zippers of the transpose checks and of the products in the residual read the rows that the
  stored entries of the range point to, which may lie outside the range, and walk the row lists
  up to its start;
* the envelope check of row `i` reads the data of the rows of its envelope, which may come
  before `a` (`(List.zipWith rowData c.lower c.diag).take a`).

So no memory bound in terms of the range size alone, or independent of `n`, is claimed. What was
measured, on the benchmark families of #9452 (peak RSS of `lake env lean`, single-threaded, of
which elaborating the certificate and checking the head take 1.6–2.0 GiB): ranges of 64 rows
took 2.4 GiB against 5.8 GiB for one `check` (ladder, 512 states) and 3.7 GiB against 13.4 GiB
(coupled ladders, 512 states), and ranges of 128 rows 4.1 GiB against 8.8 GiB (RC tree, 1023
states). With the range size fixed, the peak still grew with `n`: ranges of 64 rows took 2.0 and
2.4 GiB for ladders of 256 and 512 states, and 3.1 and 3.7 GiB for coupled ladders.

A client checks the head and each range by `decide +kernel`, in separate theorems, and combines
them with `SparseLyapunovCert.checkRows_add` and `SparseLyapunovCert.check_of_checkRows` into
`c.check n A P = true`, the hypothesis of `SparseLyapunovCert.posDef_of_check`. The soundness
theorems are therefore the same; a range proof is only a way to evaluate the same checker.

The split is exactly as complete as `check`
(`SparseLyapunovCert.check_iff_checkHead_and_checkRows`): `check` accepts if and only if the head
and every range accept. A remainder may have more than `n` rows. They do not change the matrix
`ofSparse n n`, but `check` still asks them to be diagonally dominant and to agree with the rows
below `n` that store their columns, so cutting them off would not be harmless. The head checks
them instead (`transRows` and `ddRows` from row `n` on), which costs nothing for the usual
remainder of `n` rows.

## Main definitions

* `Cslib.LinearAlgebra.transRows`, `Cslib.LinearAlgebra.ddRows`,
  `Cslib.LinearAlgebra.EnvLDLCert.envRows`: the transpose, dominance and envelope checks on a range
  of rows.
* `Cslib.LinearAlgebra.EnvLDLCert.factorsWithHead`, `EnvLDLCert.factorsWithRows`,
  `EnvLDLCert.factorsHead`, `EnvLDLCert.factorsRows`: `factorsWith` and `factors` split.
* `Cslib.LinearAlgebra.SparseLyapunovCert.checkHead`, `SparseLyapunovCert.checkRows`: the sparse
  Lyapunov check split.

## Main results

* `Cslib.LinearAlgebra.SparseLyapunovCert.check_iff_checkHead_and_checkRows`: `check` accepts if
  and only if the head and every range accept.
* `SparseLyapunovCert.check_of_checkRows`, `SparseLyapunovCert.checkRows_add`: the head and
  adjacent ranges covering the rows `0, …, n - 1` give `check`.
* `EnvLDLCert.factorsWith_iff_rows`, `EnvLDLCert.factors_iff_rows`: the same for the envelope
  checks, which other sparse certificates (decay, energy) reuse.
-/

public section

namespace Cslib.LinearAlgebra

/-! ### Transposes and dominance on a range of rows -/

section Ranges

variable {α : Type*}

/-- The rows before row `a` as a zipper keeps them: `rows.take a` reversed, after `[]` for the
missing rows when `rows` has fewer than `a` rows. `transRows` starts its zipper here. -/
private def zpast (rows : List (List (ℕ × α))) (a : ℕ) : List (List (ℕ × α)) :=
  List.replicate (a - rows.length) [] ++ (rows.take a).reverse

/-- The zipper `zpast rows i`, `rows.drop i` at row `i` reads the rows of `rows`. -/
private theorem zget_zpast (rows : List (List (ℕ × α))) (i k : ℕ) :
    zget (zpast rows i) (rows.drop i) i k = rows.getD k [] := by
  rw [zget_eq, zpast]
  split_ifs with h
  · simp only [List.getD_eq_getElem?_getD]
    rcases Nat.lt_or_ge k rows.length with hk | hk
    · rw [List.getElem?_append_right (by simp; omega), List.getElem?_reverse (by simp; omega),
        List.getElem?_take]
      simp only [List.length_take, List.length_replicate]
      rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
      congr 2
      omega
    · rw [List.getElem?_append_left (by simp; omega), List.getElem?_replicate,
        ite_eq_left_of_eq_true _ _ (eq_true (by omega)), List.getElem?_eq_none hk]
      rfl
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
    congr 2
    omega

/-- The transpose check depends on the zipper only through the rows it reads. -/
private theorem transGo_congr [Add α] [Zero α] [BEq α] (B : List (List (ℕ × α))) :
    ∀ (rs : List (List (ℕ × α))) (i : ℕ) (past future past' future' : List (List (ℕ × α))),
      (∀ k, zget past future i k = B.getD k []) → (∀ k, zget past' future' i k = B.getD k []) →
        transGo i past future rs = transGo i past' future' rs
  | [], _, _, _, _, _, _, _ => rfl
  | r :: rs, i, past, future, past', future', h, h' => by
    simp only [transGo, h, h',
      transGo_congr B rs (i + 1) _ _ _ _ (zget_step h) (zget_step h')]

private theorem transGo_append [Add α] [Zero α] [BEq α] (B : List (List (ℕ × α))) :
    ∀ (r₁ r₂ : List (List (ℕ × α))) (i : ℕ) (past future : List (List (ℕ × α))),
      (∀ k, zget past future i k = B.getD k []) →
        transGo i past future (r₁ ++ r₂) = (transGo i past future r₁ &&
          transGo (i + r₁.length) (zpast B (i + r₁.length)) (B.drop (i + r₁.length)) r₂)
  | [], r₂, i, past, future, h => by
    simpa [transGo] using transGo_congr B r₂ i _ _ _ _ h (zget_zpast B i)
  | r :: r₁, r₂, i, past, future, h => by
    simp only [List.cons_append, transGo, Bool.and_assoc,
      transGo_append B r₁ r₂ (i + 1) _ _ (zget_step h), List.length_cons,
      show i + 1 + r₁.length = i + (r₁.length + 1) by omega]

/-- Splitting `(l.drop a).take (k₁ + k₂)` at `k₁`; the first part is short only when the second
is empty. -/
private theorem take_drop_add {β : Type*} (l : List β) (a k₁ k₂ : ℕ) :
    (l.drop a).take (k₁ + k₂) = (l.drop a).take k₁ ++ (l.drop (a + k₁)).take k₂ ∧
      (((l.drop a).take k₁).length = k₁ ∨ (l.drop (a + k₁)).take k₂ = []) := by
  refine ⟨by rw [List.take_add, List.drop_drop], ?_⟩
  rcases Nat.lt_or_ge (l.length - a) k₁ with h | h
  · exact Or.inr (by simp [List.drop_eq_nil_of_le (show l.length ≤ a + k₁ by omega)])
  · exact Or.inl (by simp; omega)

/-- Whether the stored entries of the rows `a, …, a + k - 1` of `A` agree with the transposed
entries of `B`: the part of `transGo 0 [] B A` for those rows. The zipper starts with the rows of
`B` before row `a`, reversed. -/
@[expose] def transRows [Add α] [Zero α] [BEq α] (A B : List (List (ℕ × α))) (a k : ℕ) : Bool :=
  transGo a (List.replicate (a - B.length) [] ++ (B.take a).reverse) (B.drop a)
    ((A.drop a).take k)

private theorem transRows_eq [Add α] [Zero α] [BEq α] (A B : List (List (ℕ × α))) (a k : ℕ) :
    transRows A B a k = transGo a (zpast B a) (B.drop a) ((A.drop a).take k) := rfl

private theorem transRows_add_eq [Add α] [Zero α] [BEq α] (A B : List (List (ℕ × α)))
    (a k₁ k₂ : ℕ) :
    transRows A B a (k₁ + k₂) = (transRows A B a k₁ && transRows A B (a + k₁) k₂) := by
  simp only [transRows_eq]
  obtain ⟨hsplit, hlen⟩ := take_drop_add A a k₁ k₂
  rw [hsplit, transGo_append B _ _ a _ _ (zget_zpast B a)]
  rcases hlen with hlen | hnil
  · rw [hlen]
  · rw [hnil]; rfl

theorem transRows_add [Add α] [Zero α] [BEq α] {A B : List (List (ℕ × α))} {a k₁ k₂ : ℕ}
    (h₁ : transRows A B a k₁ = true) (h₂ : transRows A B (a + k₁) k₂ = true) :
    transRows A B a (k₁ + k₂) = true := by
  rw [transRows_add_eq, h₁, h₂]; rfl

/-- A range from row `0` that covers all rows of `A` is `transGo 0 [] B A`. -/
private theorem transRows_zero_of_le [Add α] [Zero α] [BEq α] {A B : List (List (ℕ × α))} {N : ℕ}
    (hA : A.length ≤ N) : transRows A B 0 N = transGo 0 [] B A := by
  simp [transRows_eq, zpast, List.take_of_length_le hA]

/-- An accepted `transGo 0 [] B A` accepts every range. -/
theorem transRows_of_transGo [Add α] [Zero α] [BEq α] {A B : List (List (ℕ × α))}
    (h : transGo 0 [] B A = true) (a k : ℕ) : transRows A B a k = true := by
  rw [← transRows_zero_of_le (show A.length ≤ a + k + A.length by omega), transRows_add_eq,
    transRows_add_eq, Bool.and_eq_true, Bool.and_eq_true, zero_add] at h
  exact h.1.2

/-- Whether the rows `a, …, a + k - 1` of `rows` are diagonally dominant by their stored entries:
the part of `ddGo 0 rows` for those rows. -/
@[expose] def ddRows (rows : List (List (ℕ × ℚ))) (a k : ℕ) : Bool :=
  ddGo a ((rows.drop a).take k)

private theorem ddGo_append :
    ∀ (r₁ r₂ : List (List (ℕ × ℚ))) (i : ℕ),
      ddGo i (r₁ ++ r₂) = (ddGo i r₁ && ddGo (i + r₁.length) r₂)
  | [], _, _ => by simp [ddGo]
  | r :: r₁, r₂, i => by
    simp only [List.cons_append, ddGo, Bool.and_assoc, ddGo_append r₁ r₂ (i + 1),
      List.length_cons, show i + 1 + r₁.length = i + (r₁.length + 1) by omega]

private theorem ddRows_add_eq (rows : List (List (ℕ × ℚ))) (a k₁ k₂ : ℕ) :
    ddRows rows a (k₁ + k₂) = (ddRows rows a k₁ && ddRows rows (a + k₁) k₂) := by
  unfold ddRows
  obtain ⟨hsplit, hlen⟩ := take_drop_add rows a k₁ k₂
  rw [hsplit, ddGo_append]
  rcases hlen with hlen | hnil
  · rw [hlen]
  · rw [hnil]; rfl

theorem ddRows_add {rows : List (List (ℕ × ℚ))} {a k₁ k₂ : ℕ} (h₁ : ddRows rows a k₁ = true)
    (h₂ : ddRows rows (a + k₁) k₂ = true) : ddRows rows a (k₁ + k₂) = true := by
  rw [ddRows_add_eq, h₁, h₂]; rfl

private theorem ddRows_zero_of_le {rows : List (List (ℕ × ℚ))} {N : ℕ} (hr : rows.length ≤ N) :
    ddRows rows 0 N = ddGo 0 rows := by
  simp [ddRows, List.take_of_length_le hr]

theorem ddRows_of_ddGo {rows : List (List (ℕ × ℚ))} (h : ddGo 0 rows = true) (a k : ℕ) :
    ddRows rows a k = true := by
  rw [← ddRows_zero_of_le (show rows.length ≤ a + k + rows.length by omega), ddRows_add_eq,
    ddRows_add_eq, Bool.and_eq_true, Bool.and_eq_true, zero_add] at h
  exact h.1.2

/-- `isSymm rows` is the range of the first `n` rows together with the rows from `n` on. -/
private theorem isSymm_eq_transRows [Add α] [Zero α] [BEq α] (rows : List (List (ℕ × α))) (n : ℕ) :
    isSymm rows = (transRows rows rows 0 n && transRows rows rows n (rows.length - n)) := by
  rw [isSymm, ← transRows_zero_of_le (show rows.length ≤ n + (rows.length - n) by omega),
    transRows_add_eq, zero_add]

private theorem ddGo_eq_ddRows (rows : List (List (ℕ × ℚ))) (n : ℕ) :
    ddGo 0 rows = (ddRows rows 0 n && ddRows rows n (rows.length - n)) := by
  rw [← ddRows_zero_of_le (show rows.length ≤ n + (rows.length - n) by omega), ddRows_add_eq,
    zero_add]

end Ranges

/-! ### Envelope certificates on a range of rows -/

namespace EnvLDLCert

variable (c : EnvLDLCert) {n : ℕ}

private theorem checkGo_length :
    ∀ (prev : List RowData) (rows : List (ℕ × List ℚ)) (ds : List ℚ)
      (ms : List (List (ℕ × ℚ))), checkGo prev rows ds ms = true →
        ds.length = rows.length ∧ ms.length = rows.length
  | _, [], [], [], _ => ⟨rfl, rfl⟩
  | prev, fr :: rows, di :: ds, m :: ms, h => by
    simp only [checkGo, Bool.and_eq_true] at h
    have := checkGo_length _ rows ds ms h.2
    simp [this]
  | _, [], [], _ :: _, h => by simp [checkGo] at h
  | _, [], _ :: _, _, h => by simp [checkGo] at h
  | _, _ :: _, [], _, h => by simp [checkGo] at h
  | _, _ :: _, _ :: _, [], h => by simp [checkGo] at h

private theorem checkGo_append :
    ∀ (prev : List RowData) (r₁ r₂ : List (ℕ × List ℚ)) (d₁ d₂ : List ℚ)
      (m₁ m₂ : List (List (ℕ × ℚ))), d₁.length = r₁.length → m₁.length = r₁.length →
        checkGo prev (r₁ ++ r₂) (d₁ ++ d₂) (m₁ ++ m₂) = (checkGo prev r₁ d₁ m₁ &&
          checkGo ((List.zipWith rowData r₁ d₁).reverse ++ prev) r₂ d₂ m₂)
  | prev, [], r₂, [], d₂, [], m₂, _, _ => by simp [checkGo]
  | prev, fr :: r₁, r₂, di :: d₁, d₂, m :: m₁, m₂, hd, hm => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hd hm
    simp only [List.cons_append, checkGo, Bool.and_assoc,
      checkGo_append _ r₁ r₂ d₁ d₂ m₁ m₂ hd hm, List.zipWith_cons_cons, List.reverse_cons,
      List.append_assoc, List.nil_append]
  | _, [], _, _ :: _, _, _, _, hd, _ => by simp at hd
  | _, _ :: _, _, [], _, _, _, hd, _ => by simp at hd
  | _, [], _, [], _, _ :: _, _, _, hm => by simp at hm
  | _, _ :: _, _, _ :: _, _, [], _, _, hm => by simp at hm

/-- Whether the rows `a, …, a + k - 1` of the `n × n` matrix with sparse rows `rows` agree with
`L * diagonal d * Lᵀ` on the envelope and store only zeros left of it: the part of
`checkGo [] c.lower c.diag rows` for those rows. The data of the rows above row `a` are those of
the rows `0, …, a - 1` of `c`. -/
@[expose] def envRows (rows : List (List (ℕ × ℚ))) (a k : ℕ) : Bool :=
  checkGo ((List.zipWith rowData c.lower c.diag).take a).reverse ((c.lower.drop a).take k)
    ((c.diag.drop a).take k) ((rows.drop a).take k)

/-- The data kept after the rows `a, …, a + k - 1`, from those kept before them. -/
private theorem prev_add (a k : ℕ) :
    (List.zipWith rowData ((c.lower.drop a).take k) ((c.diag.drop a).take k)).reverse ++
      ((List.zipWith rowData c.lower c.diag).take a).reverse =
        ((List.zipWith rowData c.lower c.diag).take (a + k)).reverse := by
  rw [← List.take_zipWith, ← List.drop_zipWith, ← List.reverse_append, ← List.take_add]

theorem envRows_add {rows : List (List (ℕ × ℚ))} {a k₁ k₂ : ℕ}
    (h₁ : c.envRows rows a k₁ = true) (h₂ : c.envRows rows (a + k₁) k₂ = true) :
    c.envRows rows a (k₁ + k₂) = true := by
  unfold envRows at *
  obtain ⟨hd, hm⟩ := checkGo_length _ _ _ _ h₁
  rw [(take_drop_add c.lower a k₁ k₂).1, (take_drop_add c.diag a k₁ k₂).1,
    (take_drop_add rows a k₁ k₂).1, checkGo_append _ _ _ _ _ _ _ hd hm, h₁, Bool.true_and,
    prev_add]
  exact h₂

/-- With lists of the same length, a range splits into adjacent ranges. -/
private theorem envRows_add_eq {rows : List (List (ℕ × ℚ))} (hd : c.diag.length = c.lower.length)
    (hr : rows.length = c.lower.length) (a k₁ k₂ : ℕ) :
    c.envRows rows a (k₁ + k₂) = (c.envRows rows a k₁ && c.envRows rows (a + k₁) k₂) := by
  unfold envRows
  rw [(take_drop_add c.lower a k₁ k₂).1, (take_drop_add c.diag a k₁ k₂).1,
    (take_drop_add rows a k₁ k₂).1, checkGo_append _ _ _ _ _ _ _ (by simp [hd])
      (by simp [hr]), prev_add]

private theorem envRows_zero_of_le {rows : List (List (ℕ × ℚ))} {N : ℕ} (hl : c.lower.length ≤ N)
    (hd : c.diag.length ≤ N) (hr : rows.length ≤ N) :
    c.envRows rows 0 N = checkGo [] c.lower c.diag rows := by
  simp [envRows, List.take_of_length_le hl, List.take_of_length_le hd,
    List.take_of_length_le hr]

theorem envRows_of_checkGo {rows : List (List (ℕ × ℚ))} (hd : c.diag.length = c.lower.length)
    (hr : rows.length = c.lower.length) (h : checkGo [] c.lower c.diag rows = true) (a k : ℕ) :
    c.envRows rows a k = true := by
  rw [← c.envRows_zero_of_le (N := a + k + c.lower.length) (by omega) (by omega) (by omega),
    c.envRows_add_eq hd hr, c.envRows_add_eq hd hr, Bool.and_eq_true, Bool.and_eq_true,
    zero_add] at h
  exact h.1.2

/-- The checks of `factorsWith` that do not walk the first `n` rows: `c.lower` and `c.diag` have
`n` entries, the rows of `L` reach the diagonal and end in `1`, and the rows of the remainder from
row `n` on, if any, pass the symmetry and dominance checks. -/
@[expose] def factorsWithHead (n : ℕ) : Bool :=
  c.lower.length == n && c.diag.length == n && envShape 0 c.lower &&
    transRows c.rem c.rem n (c.rem.length - n) && ddRows c.rem n (c.rem.length - n)

/-- The checks of `factorsWith` on the rows `a, …, a + k - 1`: the symmetry and diagonal
dominance of the remainder and the envelope check of `M - R`. -/
@[expose] def factorsWithRows (rows : List (List (ℕ × ℚ))) (a k : ℕ) : Bool :=
  transRows c.rem c.rem a k && ddRows c.rem a k && c.envRows (subRows rows c.rem) a k

variable {c}

theorem factorsWithRows_add {rows : List (List (ℕ × ℚ))} {a k₁ k₂ : ℕ}
    (h₁ : c.factorsWithRows rows a k₁ = true)
    (h₂ : c.factorsWithRows rows (a + k₁) k₂ = true) :
    c.factorsWithRows rows a (k₁ + k₂) = true := by
  simp only [factorsWithRows, Bool.and_eq_true] at *
  exact ⟨⟨transRows_add h₁.1.1 h₂.1.1, ddRows_add h₁.1.2 h₂.1.2⟩, c.envRows_add h₁.2 h₂.2⟩

/-- The head and the range of the first `n` rows give `factorsWith`. -/
theorem factorsWith_of_rows {rows : List (List (ℕ × ℚ))} (hr : rows.length = n)
    (hh : c.factorsWithHead n = true) (h : c.factorsWithRows rows 0 n = true) :
    c.factorsWith n rows = true := by
  simp only [factorsWithHead, factorsWithRows, Bool.and_eq_true, beq_iff_eq] at hh h
  obtain ⟨⟨⟨⟨hl, hd⟩, hs⟩, hT'⟩, hdd'⟩ := hh
  obtain ⟨⟨hT, hdd⟩, he⟩ := h
  have hsr : (subRows rows c.rem).length = n := (length_subRows rows c.rem).trans hr
  simp only [factorsWith, factorsLower, Bool.and_eq_true, beq_iff_eq,
    isSymm_eq_transRows c.rem n, ddGo_eq_ddRows c.rem n]
  exact ⟨⟨⟨hT, hT'⟩, hdd, hdd'⟩, ⟨⟨hl, hd⟩, hs⟩,
    by rw [← c.envRows_zero_of_le hl.le hd.le hsr.le]; exact he⟩

/-- An accepted `factorsWith` accepts the head. -/
theorem factorsWithHead_of_factorsWith {rows : List (List (ℕ × ℚ))}
    (h : c.factorsWith n rows = true) : c.factorsWithHead n = true := by
  simp only [factorsWith, factorsLower, Bool.and_eq_true, beq_iff_eq,
    isSymm_eq_transRows c.rem n, ddGo_eq_ddRows c.rem n] at h
  obtain ⟨⟨⟨-, hT'⟩, -, hdd'⟩, ⟨⟨hl, hd⟩, hs⟩, -⟩ := h
  simp only [factorsWithHead, Bool.and_eq_true, beq_iff_eq]
  exact ⟨⟨⟨⟨hl, hd⟩, hs⟩, hT'⟩, hdd'⟩

/-- An accepted `factorsWith` for `n` rows accepts every range. -/
theorem factorsWithRows_of_factorsWith {rows : List (List (ℕ × ℚ))} (hr : rows.length = n)
    (h : c.factorsWith n rows = true) (a k : ℕ) : c.factorsWithRows rows a k = true := by
  have hsr : (subRows rows c.rem).length = n := (length_subRows rows c.rem).trans hr
  simp only [factorsWith, factorsLower, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hT, hdd⟩, ⟨⟨hl, hd⟩, -⟩, hgo⟩ := h
  simp only [factorsWithRows, Bool.and_eq_true]
  exact ⟨⟨transRows_of_transGo hT a k, ddRows_of_ddGo hdd a k⟩,
    c.envRows_of_checkGo (hd.trans hl.symm) (hsr.trans hl.symm) hgo a k⟩

/-- **Checking `factorsWith` by ranges.** For `n` rows, `factorsWith` accepts if and only if the
head and every range accept. -/
theorem factorsWith_iff_rows {rows : List (List (ℕ × ℚ))} (hr : rows.length = n) :
    c.factorsWith n rows = true ↔
      c.factorsWithHead n = true ∧ ∀ a k, c.factorsWithRows rows a k = true :=
  ⟨fun h => ⟨factorsWithHead_of_factorsWith h, factorsWithRows_of_factorsWith hr h⟩,
    fun h => factorsWith_of_rows hr h.1 (h.2 0 n)⟩

/-- The checks of `factors` that do not walk the first `n` rows: the shape of `rows` and
`factorsWithHead`. -/
@[expose] def factorsHead (c : EnvLDLCert) (n : ℕ) (rows : List (List (ℕ × ℚ))) : Bool :=
  isSparseShape n n rows && c.factorsWithHead n

/-- The checks of `factors` on the rows `a, …, a + k - 1`: the symmetry of `rows` and
`factorsWithRows`. -/
@[expose] def factorsRows (c : EnvLDLCert) (rows : List (List (ℕ × ℚ))) (a k : ℕ) : Bool :=
  transRows rows rows a k && c.factorsWithRows rows a k

theorem factorsRows_add {rows : List (List (ℕ × ℚ))} {a k₁ k₂ : ℕ}
    (h₁ : c.factorsRows rows a k₁ = true) (h₂ : c.factorsRows rows (a + k₁) k₂ = true) :
    c.factorsRows rows a (k₁ + k₂) = true := by
  simp only [factorsRows, Bool.and_eq_true] at *
  exact ⟨transRows_add h₁.1 h₂.1, factorsWithRows_add h₁.2 h₂.2⟩

/-- The head and the range of the first `n` rows give `factors`. -/
theorem factors_of_rows {rows : List (List (ℕ × ℚ))} (hh : c.factorsHead n rows = true)
    (h : c.factorsRows rows 0 n = true) : c.factors n rows = true := by
  simp only [factorsHead, factorsRows, Bool.and_eq_true] at hh h
  have hl := length_of_isSparseShape hh.1
  simp only [factors, Bool.and_eq_true]
  refine ⟨⟨hh.1, ?_⟩, factorsWith_of_rows hl hh.2 h.2⟩
  rw [isSymm, ← transRows_zero_of_le hl.le]
  exact h.1

/-- **Checking `factors` by ranges.** `factors` accepts if and only if the head and every range
accept. -/
theorem factors_iff_rows {rows : List (List (ℕ × ℚ))} :
    c.factors n rows = true ↔
      c.factorsHead n rows = true ∧ ∀ a k, c.factorsRows rows a k = true := by
  refine ⟨fun h => ?_, fun h => factors_of_rows h.1 (h.2 0 n)⟩
  simp only [factors, Bool.and_eq_true] at h
  obtain ⟨⟨hs, hS⟩, hf⟩ := h
  have hl := length_of_isSparseShape hs
  simp only [factorsHead, factorsRows, Bool.and_eq_true]
  exact ⟨⟨hs, factorsWithHead_of_factorsWith hf⟩,
    fun a k => ⟨transRows_of_transGo hS a k, factorsWithRows_of_factorsWith hl hf a k⟩⟩

end EnvLDLCert

/-! ### Sparse Lyapunov certificates on a range of rows -/

namespace SparseLyapunovCert

variable {c : SparseLyapunovCert} {n : ℕ} {A P : List (List (ℕ × ℚ))}

/-- The checks of `check` that do not walk the first `n` rows: the shapes of `A`, `Aᵀ` and `P`,
the heads of both envelope certificates, and the signs of their pivots. -/
@[expose] def checkHead (c : SparseLyapunovCert) (n : ℕ) (A P : List (List (ℕ × ℚ))) : Bool :=
  isSparseShape n n A && isSparseShape n n c.At && c.P.factorsHead n P && c.P.diag.all (0 < ·) &&
    c.Q.factorsWithHead n && c.Q.diag.all (0 < ·)

/-- The checks of `check` on the rows `a, …, a + k - 1`: that `c.At` is the transpose of `A`, and
the envelope checks of `P` and of the residual `-(Aᵀ * P + P * A)`, which is recomputed only on
those rows. -/
@[expose] def checkRows (c : SparseLyapunovCert) (A P : List (List (ℕ × ℚ))) (a k : ℕ) : Bool :=
  transRows A c.At a k && transRows c.At A a k && c.P.factorsRows P a k &&
    c.Q.factorsWithRows (sparseResidual A c.At P) a k

theorem checkRows_add {a k₁ k₂ : ℕ} (h₁ : c.checkRows A P a k₁ = true)
    (h₂ : c.checkRows A P (a + k₁) k₂ = true) : c.checkRows A P a (k₁ + k₂) = true := by
  simp only [checkRows, Bool.and_eq_true] at *
  exact ⟨⟨⟨transRows_add h₁.1.1.1 h₂.1.1.1, transRows_add h₁.1.1.2 h₂.1.1.2⟩,
    EnvLDLCert.factorsRows_add h₁.1.2 h₂.1.2⟩, EnvLDLCert.factorsWithRows_add h₁.2 h₂.2⟩

/-- The shapes in the head give the length of the residual. -/
private theorem length_sparseResidual_of_head (hAt : isSparseShape n n c.At = true)
    (hP : c.P.factorsHead n P = true) : (sparseResidual A c.At P).length = n := by
  simp only [EnvLDLCert.factorsHead, Bool.and_eq_true] at hP
  rw [length_sparseResidual, length_of_isSparseShape hAt, length_of_isSparseShape hP.1, min_self]

/-- **Checking by ranges.** The head and the range of all rows give `check`, so that
`posDef_of_check` and its clients apply. Adjacent ranges combine by `checkRows_add`. -/
theorem check_of_checkRows (hh : c.checkHead n A P = true) (h : c.checkRows A P 0 n = true) :
    c.check n A P = true := by
  simp only [checkHead, checkRows, Bool.and_eq_true] at hh h
  obtain ⟨⟨⟨⟨⟨hA, hAt⟩, hP⟩, hPd⟩, hQ⟩, hQd⟩ := hh
  obtain ⟨⟨⟨hT₁, hT₂⟩, hPr⟩, hQr⟩ := h
  simp only [check, isTransposeOf, EnvLDLCert.checkPosDef, Bool.and_eq_true]
  have hR := length_sparseResidual_of_head (A := A) hAt hP
  refine ⟨⟨⟨⟨⟨hA, hAt⟩, ?_, ?_⟩, EnvLDLCert.factors_of_rows hP hPr, hPd⟩,
    EnvLDLCert.factorsWith_of_rows hR hQ hQr⟩, hQd⟩
  · rw [← transRows_zero_of_le (length_of_isSparseShape hA).le]; exact hT₁
  · rw [← transRows_zero_of_le (length_of_isSparseShape hAt).le]; exact hT₂

/-- **Checking by ranges is exactly as complete as `check`.** `check` accepts if and only if the
head and every range of rows accept. -/
theorem check_iff_checkHead_and_checkRows :
    c.check n A P = true ↔ c.checkHead n A P = true ∧ ∀ a k, c.checkRows A P a k = true := by
  refine ⟨fun h => ?_, fun h => check_of_checkRows h.1 (h.2 0 n)⟩
  simp only [check, isTransposeOf, EnvLDLCert.checkPosDef, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hA, hAt⟩, hT₁, hT₂⟩, hP, hPd⟩, hQ⟩, hQd⟩ := h
  obtain ⟨hPh, hPr⟩ := EnvLDLCert.factors_iff_rows.1 hP
  have hR := length_sparseResidual_of_head (A := A) hAt hPh
  obtain ⟨hQh, hQr⟩ := (EnvLDLCert.factorsWith_iff_rows hR).1 hQ
  simp only [checkHead, checkRows, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨hA, hAt⟩, hPh⟩, hPd⟩, hQh⟩, hQd⟩, fun a k =>
    ⟨⟨⟨transRows_of_transGo hT₁ a k, transRows_of_transGo hT₂ a k⟩, hPr a k⟩, hQr a k⟩⟩

end SparseLyapunovCert

end Cslib.LinearAlgebra
