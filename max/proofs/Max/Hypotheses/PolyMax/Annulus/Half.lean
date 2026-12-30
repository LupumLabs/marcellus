import Max.Hypotheses.PolyMax.Annulus.Maximum

/-! # A rational barrier on a right half-annulus

The real part of 2z/(R+z) is nonnegative throughout the right
half-plane and equals one on the outer circle. Inversion supplies
the inner boundary term. -/

namespace Max.Hypotheses.PolyMax.Annulus

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

/-- Closed multiplicative neighborhood of the unit circle. -/
def Band (R : ℝ) (z : ℂ) : Prop := R⁻¹ ≤ ‖z‖ ∧ ‖z‖ ≤ R

variable {R : ℝ} {z : ℂ}

theorem Band.one (h : 1 ≤ R) : Band R 1 := by
  simpa only [Band,norm_one] using And.intro (inv_le_one_of_one_le₀ h) h

theorem Band.ne_zero (h : Band R z) (hr : 0 < R) : z ≠ 0 :=
  norm_pos_iff.mp ((inv_pos.mpr hr).trans_le h.1)

theorem Band.conj (h : Band R z) : Band R (conj z) := by
  simpa only [Band,Complex.norm_conj] using h

namespace Half

def region (R : ℝ) := {z : ℂ | Band R z ∧ 0 ≤ z.re}

theorem compact (R : ℝ) : IsCompact (region R) := by
  apply (isCompact_closedBall (0:ℂ) R).of_isClosed_subset
  · exact ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)).inter
        (isClosed_le continuous_const Complex.continuous_re)
  intro z hz
  simpa only [Metric.mem_closedBall,dist_zero_right] using hz.1.2

theorem edge (h : z ∈ region R) (outer : z ∉ interior (region R)) :
    ‖z‖ = R ∨ ‖z‖ = R⁻¹ ∨ z.re = 0 := by
  by_contra! ne
  apply outer
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [continuousAt_const.eventually_lt continuous_norm.continuousAt
      (h.1.1.lt_of_ne ne.2.1.symm),continuous_norm.continuousAt.eventually_lt
        continuousAt_const (h.1.2.lt_of_ne ne.1),
    continuousAt_const.eventually_lt Complex.continuous_re.continuousAt
      (h.2.lt_of_ne ne.2.2.symm)] with w lo hi re using ⟨⟨lo.le,hi.le⟩,re.le⟩

private def arc (R : ℝ) (z : ℂ) := 2*z / (R+z)

private theorem den (hr : 0 < R) (h : 0 ≤ z.re) : (R:ℂ) + z ≠ 0 := by
  intro hz
  have he := congrArg Complex.re hz
  simp only [Complex.add_re,Complex.ofReal_re,Complex.zero_re] at he
  linarith

private theorem arc_analytic (hr : 0 < R) (h : 0 ≤ z.re) : AnalyticAt ℂ (arc R) z :=
  (analyticAt_const.mul analyticAt_id).div (analyticAt_const.add analyticAt_id) (den hr h)

private theorem arc_re (R : ℝ) (z : ℂ) :
    (arc R z).re = 2*(R*z.re + ‖z‖^2) / Complex.normSq (R+z) := by
  simp only [arc,Complex.div_re,two_mul,Complex.add_re,Complex.add_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.sq_norm,Complex.normSq_apply]
  ring

private theorem arc_nonneg (hr : 0 < R) (h : 0 ≤ z.re) : 0 ≤ (arc R z).re := by
  rw [arc_re]
  exact div_nonneg (by positivity) (Complex.normSq_nonneg _)

private theorem arc_eq (hr : 0 < R) (h : 0 ≤ z.re) (e : ‖z‖ = R) : (arc R z).re = 1 := by
  rw [arc_re,div_eq_iff (Complex.normSq_pos.mpr (den hr h)).ne']
  have sq : z.re * z.re + z.im * z.im = R^2 := by
    rw [← Complex.normSq_apply,← Complex.sq_norm,e]
  simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.ofReal_re,
    Complex.ofReal_im,e]
  linarith only [sq]

private theorem inv_re (h : 0 ≤ z.re) : 0 ≤ z⁻¹.re := by
  rw [Complex.inv_re]
  exact div_nonneg h (Complex.normSq_nonneg _)

def barrier (R : ℝ) (z : ℂ) : ℂ := 1 + arc R z + arc R z⁻¹

theorem analytic (hr : 0 < R) (h : z ∈ region R) : AnalyticAt ℂ (barrier R) z :=
  (analyticAt_const.add (arc_analytic hr h.2)).add
    ((arc_analytic hr (inv_re h.2)).comp (analyticAt_id.inv (h.1.ne_zero hr)))

theorem one_le (hr : 0 < R) (h : z ∈ region R) : 1 ≤ (barrier R z).re := by
  simp only [barrier,Complex.add_re,Complex.one_re]
  linarith only [arc_nonneg hr h.2,arc_nonneg hr (inv_re h.2)]

theorem two_le (hr : 0 < R) (h : z ∈ region R) (e : ‖z‖ = R ∨ ‖z‖ = R⁻¹) :
    2 ≤ (barrier R z).re := by
  simp only [barrier,Complex.add_re,Complex.one_re]
  rcases e with e|e
  · rw [arc_eq hr h.2 e]
    linarith only [arc_nonneg hr (inv_re h.2)]
  rw [arc_eq hr (inv_re h.2) (by rw [norm_inv,e,inv_inv])]
  linarith only [arc_nonneg hr h.2]

theorem center (R : ℝ) : (barrier R 1).re = 1 + 4/(R+1) := by
  have eq : arc R 1 = ((2/(R+1) : ℝ) : ℂ) := by simp [arc]
  rw [barrier,inv_one,eq]
  simp only [Complex.add_re,Complex.one_re,Complex.ofReal_re]
  ring

end Half

end
end Max.Hypotheses.PolyMax.Annulus
