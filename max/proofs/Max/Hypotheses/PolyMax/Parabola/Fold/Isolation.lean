import Max.Hypotheses.PolyMax.Parabola.Fold.Groups

/-! # The remaining scalar equation after all even weights cancel -/

namespace Max.Hypotheses.PolyMax.Parabola.Fold

open Filter Topology Projective.Quadratic
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {t c : Fin n → ℝ} {x : Space}

private def height (p : ℝ × ℝ) := p.2 - ((1-p.1)/2)^2

private def move (x : Space) (p : ℝ × ℝ) : Space :=
  !₂[0,(1-p.1)/2,if 0 < x 2 then Real.sqrt (height p) else -Real.sqrt (height p)]

private theorem through (axis : x 0 = 0) : move x (coeff x) = x := by
  have h : height (coeff x) = x 2^2 := by unfold height coeff; dsimp; ring
  ext i
  fin_cases i
  · exact axis.symm
  · change (1 - (1 - 2 * x 1))/2 = x 1
    ring
  · change (if 0 < x 2 then Real.sqrt (height (coeff x)) else -Real.sqrt (height (coeff x))) = x 2
    rw [h,Real.sqrt_sq_eq_abs]
    split_ifs with hx
    · exact abs_of_pos hx
    · rw [abs_of_nonpos (not_lt.mp hx),neg_neg]

private theorem chart (x : Space) : Continuous (move x) := by
  apply (PiLp.continuous_toLp 2 _).comp
    (f := fun p : ℝ × ℝ =>
      ![0,(1-p.1)/2,if 0 < x 2 then Real.sqrt (height p) else -Real.sqrt (height p)])
  apply continuous_pi
  intro i
  fin_cases i <;> simp [Matrix.cons_val_two,height] <;> (try split_ifs) <;> fun_prop

private theorem lift {p : ℝ × ℝ} (hp : 0 < height p) (x : Space) :
    move x p 2 ≠ 0 ∧ coeff (move x p) = p := by
  have sq : move x p 2 ^ 2 = height p := by
    change (if 0 < x 2 then Real.sqrt (height p) else -Real.sqrt (height p)) ^ 2 = _
    split <;> simp [Real.sq_sqrt hp.le]
  constructor
  · intro bad
    rw [bad,zero_pow (by decide)] at sq
    exact hp.ne sq
  · apply Prod.ext
    · change 1 - 2 * ((1-p.1)/2) = p.1
      ring
    · change ((1-p.1)/2)^2 + move x p 2 ^ 2 = p.2
      rw [sq,height]
      ring

theorem odd_level (axis : x 0 = 0) (off : x 2 ≠ 0)
    (iso : x ∈ isolatedLocus (site ∘ t) c) (cancel : ∀ u ∈ nodes t, group t c u = 0) :
    ∀ᶠ p in 𝓝 (coeff x),
      scalar (nodes t) (odd t c) (3/2) p = scalar (nodes t) (odd t c) (3/2) (coeff x) →
        p = coeff x := by
  have hp : 0 < height (coeff x) := by
    rw [show height (coeff x) = x 2^2 by unfold height coeff; dsimp; ring]
    exact sq_pos_of_ne_zero off
  have hc : Continuous height := by unfold height; fun_prop
  have lim : Tendsto (move x) (𝓝 (coeff x)) (𝓝 x) := by
    simpa only [through axis] using (chart x).tendsto (coeff x)
  have second := ((field axis off).mp iso.1).2.1
  filter_upwards [lim.eventually iso.2,hc.continuousAt.eventually (lt_mem_nhds hp)] with p near pos
  intro h
  obtain ⟨nz,eq⟩ := lift pos x
  suffices move x p = x from eq.symm.trans (congrArg coeff this)
  apply near
  apply (field (x := move x p) rfl nz).mpr
  rw [eq]
  refine ⟨?_,h.trans second,?_⟩
  · exact Finset.sum_eq_zero fun u hu => by rw [cancel u hu,zero_div]
  · exact Finset.sum_eq_zero fun u hu => by rw [cancel u hu,zero_div,mul_zero]

end
end Max.Hypotheses.PolyMax.Parabola.Fold
