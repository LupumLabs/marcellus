import Max.Hypotheses.PolyMax.Sheet.Orthant.Moment

/-! # The metric inequalities on every softened sign branch -/

namespace Max.Hypotheses.PolyMax.Sheet.Orthant

open Relative

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {j : Fin n} {t : ℝ}

def separation (p : Fin n → Space) (i l : Fin n) : ℝ := dist (p i) (p l)

private theorem abs_lift (ht : 0 < t) (s : Signs n) (x : Space) (i : Fin n) :
    |v j (lift p j t s x) i| =
      Real.sqrt (Soft.square p t x j) / Real.sqrt (Soft.square p t x i) := by
  have hj := radial_pos ht p x j
  have hi := radial_pos ht p x i
  by_cases eq : i = j
  · subst i
    simp [v,hj.ne']
  simp only [v,dif_neg eq,lift,abs_div,abs_mul,abs_of_pos hj,abs_of_pos hi]
  cases h : s i <;> simp [polarity]

/-- An arbitrary mask is allowed since the anchor itself is hardwired to one. -/
theorem triangle (ht : 0 < t) (s : Signs n) (x : Space) :
    Triangle (separation p) (Real.sqrt (Soft.square p t x j)) (v j (lift p j t s x)) := by
  let d i := Real.sqrt (Soft.square p t x i)
  have pos (i) : 0 < d i := radial_pos ht p x i
  have sq (i) : (d i)^2 = dist x (p i)^2 + t^2 :=
    Real.sq_sqrt (Soft.square_pos p ht.ne' x i).le
  have weak (i) : dist x (p i) ≤ d i := by
    apply le_of_sq_le_sq _ (pos _).le
    rw [sq]
    exact le_add_of_nonneg_right (sq_nonneg t)
  have scale (i) : |v j (lift p j t s x) i| = d j / d i := abs_lift ht s x i
  refine ⟨pos _,?_,fun _ _ => dist_nonneg,?_,?_⟩
  · intro i
    apply abs_ne_zero.mp
    rw [scale]
    exact div_ne_zero (pos j).ne' (pos i).ne'
  · intro i l
    have up : separation p i l ≤ d i + d l :=
      (dist_triangle_left _ _ _).trans (add_le_add (weak _) (weak _))
    rw [scale,scale]
    change separation p i l * _ * _ ≤ d j * _
    have hi := pos i
    have hl := pos l
    have hj := pos j
    field_simp
    linarith
  intro i l
  have low : d i ≤ d l + separation p i l := by
    have sep : 0 ≤ separation p i l := dist_nonneg
    apply le_of_sq_le_sq _ (add_nonneg (pos _).le sep)
    have le : dist x (p i) ≤ dist x (p l) + separation p i l :=
      dist_triangle_right _ _ _
    have e := pow_le_pow_left₀ dist_nonneg le 2
    have c := mul_le_mul_of_nonneg_right (weak l) sep
    nlinarith [sq i,sq l]
  rw [scale,scale]
  change d j * _ ≤ d j * _ + _
  have hi := pos i
  have hl := pos l
  have hj := pos j
  field_simp
  linarith

end
end Max.Hypotheses.PolyMax.Sheet.Orthant
