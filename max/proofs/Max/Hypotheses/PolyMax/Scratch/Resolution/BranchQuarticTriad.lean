import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchQuarticNodal

/-! # Three nodal lines and their two exact averages

Trace and stationarity make the odd tangent coefficient a binary
harmonic cubic. Starting at a node and turning by sixty degrees either
way therefore gives two more nodes. On these three lines the sums of
the middle and final quartic coefficients are −3/2 and 9/8 respectively.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchQuarticTriad

open BranchQuarticTensor BranchQuarticLine BranchQuarticPeak BranchQuarticNodal
open BranchQuarticChoice BranchBinarySlice HeightMomentFrame
open BranchHarmonicCubic (unit)
open BranchHarmonicPeak (orthogonal)

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {u : Fin n → Space} {b : Fin n → ℝ} {t : ℝ}

def r := Real.sqrt (3/4)

theorem rsq : r^2 = 3/4 := Real.sq_sqrt (by norm_num)

private theorem exchange (v w x y : Space) :
    form u b v w x y = form u b x y v w := by
  rw [swap₂,swap₁,swap₃,swap₂ u b x]

private theorem sum (one : ∀ i, ‖u i‖ = 1) (b : Fin n → ℝ) (v w : Space) :
    form u b v w (basis 0) (basis 0) + form u b v w (basis 1) (basis 1) +
      form u b v w (basis 2) (basis 2) = 0 := by
  rw [exchange,exchange v w,exchange v w]
  simpa only [Fin.sum_univ_three] using trace u b one v w

private theorem nodes (one : ∀ i, ‖u i‖ = 1) (h : Peak u b)
    (zero : odd u b (basis 2) = 0) (ht : t^2 = 1/4) : Node u b (ray r t) := by
  obtain ⟨len,perp⟩ := along (s := r) (t := t) (by rw [rsq,ht]; norm_num)
  refine ⟨len,perp,?_⟩
  have a := sum one b (basis 1) (basis 0)
  have d := sum one b (basis 1) (basis 2)
  rw [swap₂ u b _ (basis 0) (basis 1),swap₃ u b _ _ (basis 0) (basis 1),
    h.axis _ (by decide)] at a
  rw [swap₂ u b _ (basis 2) (basis 1),swap₃ u b _ _ (basis 2) (basis 1),
    h.axis _ (by decide),swap₂ u b _ (basis 2) (basis 0),swap₃ u b _ _ (basis 2) (basis 0)] at d
  unfold odd at zero ⊢
  rw [ray,triple,ht,zero,mul_zero,rsq,show r^3 = r*(3/4) by rw [← rsq]; ring]
  rw [zero] at d
  have ne : form u b (basis 1) (basis 0) (basis 0) (basis 2) = 0 := by linarith
  rw [ne]
  linarith only [congrArg (r * ·) a]

theorem middle_sum (one : ∀ i, ‖u i‖ = 1) (h : Peak u b) :
    middle u b (basis 2) + middle u b (ray r (1/2)) + middle u b (ray r (-1/2)) =
      -(3/2) := by
  have z := sum one b (basis 1) (basis 1)
  have p := h.value
  unfold quart at p
  simp only [middle,ray,pair,rsq]
  linarith only [z,p]

theorem final_sum (one : ∀ i, ‖u i‖ = 1) (h : Peak u b) :
    quart u b (basis 2) + quart u b (ray r (1/2)) + quart u b (ray r (-1/2)) =
      9/8 := by
  have x := sum one b (basis 0) (basis 0)
  have y := sum one b (basis 1) (basis 1)
  have z := sum one b (basis 2) (basis 2)
  rw [exchange (basis 0) (basis 0) (basis 1) (basis 1)] at x
  rw [exchange (basis 2) (basis 2) (basis 0) (basis 0),
    exchange (basis 2) (basis 2) (basis 1) (basis 1)] at z
  have p := h.value
  have rf : r^4 = (3/4)^2 := by rw [← rsq]; ring
  simp only [ray,line,rsq,rf]
  unfold quart at p ⊢
  linarith only [x,y,z,p]

theorem select (one : ∀ i, ‖u i‖ = 1) (h : Peak u b) (zero : odd u b (basis 2) = 0) :
    ∃ w, Node u b w ∧ Good (middle u b w) (quart u b w) := by
  have a : Node u b (basis 2) := ⟨unit _,orthogonal (by decide),zero⟩
  have c := nodes one h zero (t := 1/2) (by norm_num)
  have d := nodes one h zero (t := -1/2) (by norm_num)
  rcases choose (a.bounds h) (c.bounds h) (d.bounds h) (middle_sum one h) (final_sum one h)
    with g|g|g
  · exact ⟨_,a,g⟩
  · exact ⟨_,c,g⟩
  exact ⟨_,d,g⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchQuarticTriad
