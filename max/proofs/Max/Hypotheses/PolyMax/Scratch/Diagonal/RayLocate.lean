import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayGrid

/-! # Locating a gap scale from the contribution of a single source

Let a be a nearest source, r the gap, and j any label whose
inverse-cube contribution multiplied by r lies between t/4 and t.
The gap belongs to one of two fixed spatial shells. Their sizes
depend only on a, j and t, including when the two labels coincide.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayLocate

open Resolution.SplitScale RayGrid

set_option autoImplicit false
noncomputable section

variable {u r d b t : ℝ}

theorem close (rp : 0 < r) (dp : 0 < d) (bp : 0 < b) (tp : 0 < t)
    (lo : t/4 ≤ r * (b/d^3)) (hi : r * (b/d^3) ≤ t) (ge : r ≤ d) (le : d ≤ 3*r) :
    let R := 2 * Real.sqrt (b/t)
    0 < R ∧ r < 2*R ∧ R ≤ 256*r := by
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)] at lo
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)] at hi
  have high : r^2 ≤ 4*(b/t) := by
    rw [← mul_div_assoc,le_div_iff₀ tp]
    apply le_of_mul_le_mul_left _ rp
    linarith only [lo,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ rp.le ge 3) tp.le]
  have low : b/t ≤ 27*r^2 := by
    rw [div_le_iff₀ tp]
    apply le_of_mul_le_mul_left _ rp
    linarith only [hi,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dp.le le 3) tp.le]
  have sq := Real.sq_sqrt (div_nonneg bp.le tp.le)
  refine ⟨by positivity,?_,?_⟩
  · have h : r ≤ 2*Real.sqrt (b/t) := by
      apply le_of_sq_le_sq _ (by positivity)
      linarith only [sq,high]
    change r < 2*(2*Real.sqrt (b/t))
    linarith only [h,rp]
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [sq,low,sq_nonneg r]

theorem far (rp : 0 < r) (dp : 0 < d) (bp : 0 < b) (tp : 0 < t)
    (lo : t/4 ≤ r * (b/d^3)) (hi : r * (b/d^3) ≤ t) (ge : 2*r < u)
    (left : u ≤ r+d) (right : d ≤ r+u) :
    let R := 4*t*u^3/b
    0 < R ∧ r < 2*R ∧ R ≤ 256*r := by
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)] at lo
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)] at hi
  have up : 0 < u := by linarith
  have high := pow_le_pow_left₀ dp.le (show d ≤ 3*u/2 by linarith) 3
  have low := pow_le_pow_left₀ up.le (show u ≤ 2*d by linarith) 3
  refine ⟨by positivity,?_,?_⟩
  · rw [← mul_div_assoc,lt_div_iff₀ bp]
    linarith only [hi,mul_le_mul_of_nonneg_left high tp.le,
      mul_pos tp (pow_pos up 3)]
  rw [div_le_iff₀ bp]
  linarith only [lo,mul_le_mul_of_nonneg_left low tp.le,mul_pos rp bp]

variable {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {x : Space} {i j : Fin n}

abbrev Pair (n : ℕ) := Fin n × Fin n × Bool

def anchor (p : Fin n → Space) (z : Pair n) := p z.1

def radius (p : Fin n → Space) (q : Fin n → ℝ) (t : ℝ) (z : Pair n) :=
  if z.2.2 then 2 * Real.sqrt (|q z.2.1|/t)
  else 4*t*dist (p z.1) (p z.2.1)^3/|q z.2.1|

def term (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (j : Fin n) :=
  gap p x * (|q j|/dist x (p j)^3)

theorem locate (off : ∀ i, x ≠ p i) (live : q j ≠ 0) (tp : 0 < t)
    (lo : t/4 ≤ term p q x j) (hi : term p q x j ≤ t) :
    ∃ z : Pair n, Shell p (anchor p z) (radius p q t z) x := by
  obtain ⟨i,_,eq⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun k => dist x (p k))
  change gap p x = dist x (p i) at eq
  have rp := gap_pos off
  have dp := dist_pos.mpr (off j)
  have bp := abs_pos.mpr live
  rcases le_or_gt (dist (p i) (p j)) (2 * gap p x) with near|wide
  · refine ⟨(i,j,true),?_⟩
    rw [Shell,anchor,← eq]
    exact close rp dp bp tp lo hi (nearest p x j)
      (by linarith only [dist_triangle x (p i) (p j),eq,near])
  refine ⟨(i,j,false),?_⟩
  rw [Shell,anchor,← eq]
  exact far rp dp bp tp lo hi wide (by
    rw [eq,dist_comm x]
    exact dist_triangle _ _ _) (by rw [eq]; exact dist_triangle _ _ _)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayLocate
