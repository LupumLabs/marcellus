import Max.BackwardEuler.AttenuatedGridRow

/-! # Exact positive terms of a grid row

Discarding zero entries preserves the unit sum and both integer-coordinate
identities. On the common grid the resulting list is a polygon replay row with
one to three strictly positive entries in support order.
-/

namespace Max.AttenuatedGridRow

set_option autoImplicit false

open AttenuatedPolygonCertificate (ExactRow Vertex damping transform)

namespace Weights

private def rawTerms (w : Weights) (D : ℤ) (a b c : Point) : List (ℚ × Vertex) :=
  [((w.n0 : ℚ) / w.den, physical D a), ((w.n1 : ℚ) / w.den, physical D b),
    ((w.n2 : ℚ) / w.den, physical D c)]

def positiveTerms (w : Weights) (D : ℤ) (a b c : Point) : List (ℚ × Vertex) :=
  (w.rawTerms D a b c).filter fun t => decide (0 < t.1)

theorem positiveTerms_pos {w : Weights} {D : ℤ} {a b c : Point} {t : ℚ × Vertex}
    (ht : t ∈ w.positiveTerms D a b c) : 0 < t.1 :=
  of_decide_eq_true (List.mem_filter.mp ht).2

theorem positiveTerms_length_le (w : Weights) (D : ℤ) (a b c : Point) :
    (w.positiveTerms D a b c).length ≤ 3 :=
  List.length_filter_le ..

/-- Membership of all supplied vertices implies membership of every retained vertex. -/
theorem positiveTerms_mem {w : Weights} {D : ℤ} {a b c : Point} {vertices : Array Vertex}
    (ha : physical D a ∈ vertices) (hb : physical D b ∈ vertices) (hc : physical D c ∈ vertices) :
    ∀ t ∈ w.positiveTerms D a b c, t.2 ∈ vertices := by
  intro t ht
  have h := (List.mem_filter.mp ht).1
  simp only [rawTerms, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> assumption

private theorem filter_pos_sum (ts : List (ℚ × Vertex)) (f : ℚ × Vertex → ℚ)
    (zero : ∀ v : Vertex, f (0, v) = 0) (nonneg : ∀ t ∈ ts, 0 ≤ t.1) :
    ((ts.filter fun t => decide (0 < t.1)).map f).sum = (ts.map f).sum := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨q, v⟩ := t
    have hq := nonneg (q, v) (by simp)
    have tail := ih (fun t ht => nonneg t (List.mem_cons_of_mem _ ht))
    by_cases pos : 0 < q
    · simp [pos, tail]
    · have h : q = 0 := le_antisymm (le_of_not_gt pos) hq
      subst q
      simp [zero, tail]

private theorem coordinate_of_cross {L D E r s t x y z p : ℤ} (hL : 0 < L) (hD : 0 < D)
    (hE : 0 < E) (h : L * (r * x + s * y + t * z) = E * p) :
    (r : ℚ) / E * ((x : ℚ) / D) + ((s : ℚ) / E * ((y : ℚ) / D) +
      (t : ℚ) / E * ((z : ℚ) / D)) = (p : ℚ) / (L * D : ℤ) := by
  have hLq : (L : ℚ) ≠ 0 := by exact_mod_cast hL.ne'
  have hDq : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  have hEq : (E : ℚ) ≠ 0 := by exact_mod_cast hE.ne'
  have hq : (L : ℚ) * (r * x + s * y + t * z) = E * p := by exact_mod_cast h
  push_cast
  calc
    _ = ((r : ℚ) * x + s * y + t * z) / ((E : ℚ) * D) := by ring
    _ = _ := by
      apply (div_eq_div_iff (mul_ne_zero hEq hDq) (mul_ne_zero hLq hDq)).2
      linear_combination (D : ℚ) * hq

theorem exactRow {w : Weights} {D L : ℤ} {P a b c : Point} {vertices : Array Vertex}
    (hD : 0 < D) (hL : 0 < L) (hw : w.Bounded) (haff : w.Affine L P a b c)
    (members : ∀ t ∈ w.positiveTerms D a b c, t.2 ∈ vertices) :
    ExactRow vertices (physical (L * D) P) (w.positiveTerms D a b c) := by
  have hEq : (0 : ℚ) < w.den := by exact_mod_cast hw.den_pos
  have hn {t : ℚ × Vertex} (ht : t ∈ w.rawTerms D a b c) : 0 ≤ t.1 := by
    simp only [rawTerms, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact div_nonneg (by exact_mod_cast hw.n0_bounds.1) hEq.le
    · exact div_nonneg (by exact_mod_cast hw.n1_bounds.1) hEq.le
    · exact div_nonneg (by exact_mod_cast hw.n2_bounds.1) hEq.le
  have sums (f : ℚ × Vertex → ℚ) (zero : ∀ v, f (0, v) = 0) :
      ((w.positiveTerms D a b c).map f).sum = ((w.rawTerms D a b c).map f).sum :=
    filter_pos_sum _ _ zero (fun _ ht => hn ht)
  refine ⟨members, fun _ ht => (positiveTerms_pos ht).le, ?_, ?_, ?_⟩
  · rw [sums _ (fun _ => rfl)]
    have hsum : (w.n0 : ℚ) + w.n1 + w.n2 = w.den := by exact_mod_cast haff.sum_eq
    simp [rawTerms, ← add_div, ← add_assoc, hsum, hEq.ne']
  · rw [sums _ (by intro _; exact zero_mul _)]
    simpa [rawTerms, physical] using coordinate_of_cross hL hD hw.den_pos haff.x_eq
  · rw [sums _ (by intro _; exact zero_mul _)]
    simpa [rawTerms, physical] using coordinate_of_cross hL hD hw.den_pos haff.y_eq

/-- The retained positive terms in grid support order satisfy the existing replay
contract at the original physical transform. -/
theorem transported_exactRow {w : Weights} {D : ℤ} {b : ℕ} {s p q r : Point}
    {vertices : Array Vertex} (hD : 0 < D) (hb : OutputBound b D w)
    (haff : w.Affine (factor b) (transport b s) p q r)
    (members : ∀ t ∈ w.positiveTerms D p q r, t.2 ∈ vertices) :
    let ts := w.positiveTerms D p q r
    0 < ts.length ∧ ts.length ≤ 3 ∧ (∀ t ∈ ts, 0 < t.1) ∧
      ExactRow vertices (transform (damping b) (physical D s)) ts := by
  have exact := exactRow hD (factor_pos b) hb.toBounded haff members
  rw [physical_transport hD] at exact
  refine ⟨?_, positiveTerms_length_le .., fun _ ht => positiveTerms_pos ht, exact⟩
  by_contra! empty
  have nil := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp empty)
  have sum := exact.sum_weight
  simp [nil] at sum

end Weights

/-- An interior damped anchor, a vertical descending edge, and a target on a
triangle edge exercise the three-, two-, and zero-weight formulas. -/
theorem exact_controls :
    triangle (factor 1) (transport 1 (5, 0)) (0, 0) (0, -5) (5, 0) = ⟨250, 75, 100, 75⟩ ∧
    segment 10 (10, 0) (1, 3) (1, -2) = ⟨50, 20, 30, 0⟩ ∧
    (triangle 10 (0, -20) (0, 0) (0, -5) (5, 0)).positiveTerms 20 (0, 0) (0, -5) (5, 0) =
      [(3 / 5, (0, 0)), (2 / 5, (0, -1 / 4))] := by decide +kernel

end Max.AttenuatedGridRow

/-- info: 'Max.AttenuatedGridRow.Weights.transported_exactRow' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.AttenuatedGridRow.Weights.transported_exactRow
