import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Navier.HangingFaceFlux.RepairContract.RectangularSweep.Reflection.Energy

/-! Whole-edge scalar trace completion on the unit square. Endpoint identities refer to
classical functions or to polynomial representatives. -/

open Set Polynomial

namespace Navier.HangingFaceFlux.RepairContract.RectangularSweep.SquareLift

noncomputable section

/-- Reflection across the diagonal from the lower left corner to the upper right. -/
def diagonal (z : ℂ) : ℂ := ⟨z.im, z.re⟩

/-- Rotation through half a turn about the center of the unit square. -/
def halfTurn : ℂ → ℂ := Reflection.chart (some 1) (some 1)

/-- Reflection across the diagonal from the lower right corner to the upper left. -/
def antiDiagonal (z : ℂ) : ℂ := halfTurn (diagonal z)

theorem diagonal_continuous : Continuous diagonal :=
  Complex.equivRealProdCLM.symm.continuous.comp
    (Complex.continuous_im.prodMk Complex.continuous_re)

theorem diagonal_fixed {z : ℂ} (hz : z.re = z.im) : diagonal z = z :=
  Complex.ext hz.symm hz

theorem antiDiagonal_fixed {z : ℂ} (hz : z.re + z.im = 1) : antiDiagonal z = z := by
  apply Complex.ext
  · change 1 - z.im = z.re
    linarith
  · change 1 - z.re = z.im
    linarith

/-- Retain the triangle containing the prescribed bottom and left edges. -/
def foldTwo (w : ℂ → ℝ) (z : ℂ) : ℝ :=
  if z.re + z.im ≤ 1 then w z else w (antiDiagonal z)

/-- The three pullbacks from the retained left, right, and bottom triangles. -/
def topBranch (w : ℂ → ℝ) (z : ℂ) : ℝ :=
  w (antiDiagonal z) + w (diagonal z) - w (halfTurn z)

/-- Modify the top triangle, retaining the prescribed bottom, left, and right edges. -/
def foldThree (w : ℂ → ℝ) (z : ℂ) : ℝ :=
  if z.im ≤ z.re then w z else if z.re + z.im ≤ 1 then w z else topBranch w z

theorem topBranch_eq_of_diagonal (w : ℂ → ℝ) {z : ℂ} (hz : z.re = z.im) :
    topBranch w z = w z := by
  simp [topBranch, antiDiagonal, diagonal_fixed hz]

theorem topBranch_eq_of_antiDiagonal (w : ℂ → ℝ) {z : ℂ} (hz : z.re + z.im = 1) :
    topBranch w z = w z := by
  have h : diagonal z = halfTurn z := by
    apply Complex.ext
    · change z.im = 1 - z.re
      linarith
    · change z.re = 1 - z.im
      linarith
  rw [topBranch, antiDiagonal_fixed hz, h, add_sub_cancel_right]

theorem foldTwo_eq_pullback (w : ℂ → ℝ) {z : ℂ} (hz : 1 ≤ z.re + z.im) :
    foldTwo w z = w (antiDiagonal z) := by
  rcases eq_or_lt_of_le hz with h | h
  · simp [foldTwo, h, antiDiagonal_fixed h.symm]
  · simp [foldTwo, not_le.mpr h]

theorem foldThree_eq_topBranch (w : ℂ → ℝ) {z : ℂ}
    (hx : z.re ≤ z.im) (hy : 1 ≤ z.re + z.im) : foldThree w z = topBranch w z := by
  rcases eq_or_lt_of_le hx with h | h
  · simp [foldThree, h, topBranch_eq_of_diagonal w h]
  · rcases eq_or_lt_of_le hy with k | k
    · simp [foldThree, not_le.mpr h, k, topBranch_eq_of_antiDiagonal w k.symm]
    · simp [foldThree, not_le.mpr h, not_le.mpr k]

theorem continuous_foldTwo {w : ℂ → ℝ} (hw : Continuous w) : Continuous (foldTwo w) := by
  have h : Continuous antiDiagonal :=
    (Reflection.chart_isometry (some 1) (some 1)).continuous.comp diagonal_continuous
  exact hw.if_le (hw.comp h) (Complex.continuous_re.add Complex.continuous_im)
    continuous_const (fun _ hz => congrArg w (antiDiagonal_fixed hz).symm)

theorem continuous_foldThree {w : ℂ → ℝ} (hw : Continuous w) :
    Continuous (foldThree w) := by
  have hh : Continuous halfTurn := (Reflection.chart_isometry (some 1) (some 1)).continuous
  have htop : Continuous (topBranch w) :=
    ((hw.comp (hh.comp diagonal_continuous)).add (hw.comp diagonal_continuous)).sub (hw.comp hh)
  refine hw.if_le (hw.if_le htop (Complex.continuous_re.add Complex.continuous_im)
    continuous_const (fun _ hz => (topBranch_eq_of_antiDiagonal w hz).symm))
    Complex.continuous_im Complex.continuous_re ?_
  intro z hz
  split_ifs with h
  · rfl
  · exact (topBranch_eq_of_diagonal w hz.symm).symm

/-- Reverse the parameter of an entire edge. -/
def reverseEdge (f : Polynomial ℝ) : Polynomial ℝ := f.comp (C 1 - X)

@[simp] theorem eval_reverseEdge (f : Polynomial ℝ) (t : ℝ) :
    (reverseEdge f).eval t = f.eval (1 - t) := by simp [reverseEdge, eval_comp]

theorem degree_reverseEdge_le (f : Polynomial ℝ) :
    (reverseEdge f).natDegree ≤ f.natDegree := by
  unfold reverseEdge
  apply natDegree_comp_le.trans
  have h : (C (1 : ℝ) - X).natDegree ≤ 1 := by
    simpa using (natDegree_sub_le (C (1 : ℝ)) X)
  simpa using Nat.mul_le_mul_left f.natDegree h

/-- A degree bound holds on each whole edge, with equal polynomial values at shared vertices. -/
structure BoundaryPolynomial (p : ℕ) where
  bottom : Polynomial ℝ
  left : Polynomial ℝ
  right : Polynomial ℝ
  top : Polynomial ℝ
  bottom_degree : bottom.natDegree ≤ p
  left_degree : left.natDegree ≤ p
  right_degree : right.natDegree ≤ p
  top_degree : top.natDegree ≤ p
  lowerLeft : bottom.eval 0 = left.eval 0
  lowerRight : bottom.eval 1 = right.eval 0
  upperLeft : top.eval 0 = left.eval 1
  upperRight : top.eval 1 = right.eval 1

def completeTwo {p : ℕ} (b l : Polynomial ℝ) (hb : b.natDegree ≤ p) (hl : l.natDegree ≤ p)
    (h : b.eval 0 = l.eval 0) : BoundaryPolynomial p where
  bottom := b
  left := l
  right := reverseEdge b
  top := reverseEdge l
  bottom_degree := hb
  left_degree := hl
  right_degree := (degree_reverseEdge_le b).trans hb
  top_degree := (degree_reverseEdge_le l).trans hl
  lowerLeft := h
  lowerRight := by simp
  upperLeft := by simp
  upperRight := by simpa using h.symm

def completeThree {p : ℕ} (b l r : Polynomial ℝ) (hb : b.natDegree ≤ p)
    (hl : l.natDegree ≤ p) (hr : r.natDegree ≤ p) (h : b.eval 0 = l.eval 0)
    (k : b.eval 1 = r.eval 0) : BoundaryPolynomial p where
  bottom := b
  left := l
  right := r
  top := reverseEdge l + r - reverseEdge b
  bottom_degree := hb
  left_degree := hl
  right_degree := hr
  top_degree := (natDegree_sub_le _ _).trans (max_le
    ((natDegree_add_le _ _).trans (max_le ((degree_reverseEdge_le l).trans hl) hr))
    ((degree_reverseEdge_le b).trans hb))
  lowerLeft := h
  lowerRight := k
  upperLeft := by simp [k]
  upperRight := by simp [h]

/-- Classical equalities along the complete closed edges of the unit square. -/
structure HasClassicalTrace {p : ℕ} (w : ℂ → ℝ) (f : BoundaryPolynomial p) : Prop where
  bottom : ∀ t ∈ Icc (0 : ℝ) 1, w ⟨t, 0⟩ = f.bottom.eval t
  left : ∀ t ∈ Icc (0 : ℝ) 1, w ⟨0, t⟩ = f.left.eval t
  right : ∀ t ∈ Icc (0 : ℝ) 1, w ⟨1, t⟩ = f.right.eval t
  top : ∀ t ∈ Icc (0 : ℝ) 1, w ⟨t, 1⟩ = f.top.eval t

private theorem reverse_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 1 - t ∈ Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩

/-- Prescribe bottom and left along the complete edges. The two new polynomials are
the reversed left and bottom data. The shared lower left value follows from these hypotheses. -/
theorem foldTwo_trace {p : ℕ} {w : ℂ → ℝ} {b l : Polynomial ℝ}
    (hb : b.natDegree ≤ p) (hl : l.natDegree ≤ p)
    (bottom : ∀ t ∈ Icc (0 : ℝ) 1, w ⟨t, 0⟩ = b.eval t)
    (left : ∀ t ∈ Icc (0 : ℝ) 1, w ⟨0, t⟩ = l.eval t) :
    HasClassicalTrace (foldTwo w) (completeTwo b l hb hl
      ((bottom 0 (by simp)).symm.trans (left 0 (by simp)))) := by
  constructor
  · intro t ht
    simpa [foldTwo, completeTwo, ht.2] using bottom t ht
  · intro t ht
    simpa [foldTwo, completeTwo, ht.2] using left t ht
  · intro t ht
    rw [foldTwo_eq_pullback w (z := ⟨1, t⟩) (by change 1 ≤ 1 + t; linarith [ht.1])]
    rw [show antiDiagonal ⟨1, t⟩ = ⟨1 - t, 0⟩ by simp [antiDiagonal, diagonal, halfTurn,
      Reflection.chart, Reflection.axis]]
    simpa [completeTwo] using bottom (1 - t) (reverse_mem ht)
  · intro t ht
    rw [foldTwo_eq_pullback w (z := ⟨t, 1⟩) (by change 1 ≤ t + 1; linarith [ht.1])]
    rw [show antiDiagonal ⟨t, 1⟩ = ⟨0, 1 - t⟩ by simp [antiDiagonal, diagonal, halfTurn,
      Reflection.chart, Reflection.axis]]
    simpa [completeTwo] using left (1 - t) (reverse_mem ht)

/-- Prescribe bottom, left and right. The new top polynomial is
`l(1 - t) + r(t) - b(1 - t)` over the complete edge. -/
theorem foldThree_trace {p : ℕ} {w : ℂ → ℝ} {b l r : Polynomial ℝ}
    (hb : b.natDegree ≤ p) (hl : l.natDegree ≤ p) (hr : r.natDegree ≤ p)
    (bottom : ∀ t ∈ Icc (0 : ℝ) 1, w ⟨t, 0⟩ = b.eval t)
    (left : ∀ t ∈ Icc (0 : ℝ) 1, w ⟨0, t⟩ = l.eval t)
    (right : ∀ t ∈ Icc (0 : ℝ) 1, w ⟨1, t⟩ = r.eval t) :
    HasClassicalTrace (foldThree w) (completeThree b l r hb hl hr
      ((bottom 0 (by simp)).symm.trans (left 0 (by simp)))
      ((bottom 1 (by simp)).symm.trans (right 0 (by simp)))) := by
  constructor
  · intro t ht
    simpa [foldThree, completeThree, ht.1] using bottom t ht
  · intro t ht
    simpa [foldThree, completeThree, ht.2] using left t ht
  · intro t ht
    simpa [foldThree, completeThree, ht.2] using right t ht
  · intro t ht
    rw [foldThree_eq_topBranch w (z := ⟨t, 1⟩) ht.2
      (by change 1 ≤ t + 1; linarith [ht.1])]
    rw [topBranch,
      show antiDiagonal ⟨t, 1⟩ = ⟨0, 1 - t⟩ by simp [antiDiagonal, diagonal, halfTurn,
        Reflection.chart, Reflection.axis],
      show halfTurn ⟨t, 1⟩ = ⟨1 - t, 0⟩ by simp [halfTurn, Reflection.chart, Reflection.axis]]
    change w ⟨0, 1 - t⟩ + w ⟨1, t⟩ - w ⟨1 - t, 0⟩ = _
    rw [left _ (reverse_mem ht), right _ ht, bottom _ (reverse_mem ht)]
    simp [completeThree]

end
end Navier.HangingFaceFlux.RepairContract.RectangularSweep.SquareLift
