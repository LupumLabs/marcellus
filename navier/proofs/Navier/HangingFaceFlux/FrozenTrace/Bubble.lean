import Navier.HangingFaceFlux.FrozenTrace.Flux

/-! A conforming polynomial trial potential with exactly computed nonzero energy. -/

open MeasureTheory Set
open scoped BigOperators

namespace Navier.HangingFaceFlux.FrozenTrace

noncomputable section

def bubbleLeaf : Leaf := .inl ⟨(0,0), by decide⟩
def shape (x : ℝ) : ℝ := x * (1 - x)
def slope (x : ℝ) : ℝ := 1 - 2 * x

def bubble (ε : ℝ) (z : ℂ) : ℝ := ε * shape z.re * shape z.im

/-- Only the retained southwest square carries the potential. -/
def potential (ε : ℝ) (c : Leaf) : ℂ → ℝ := if c = bubbleLeaf then bubble ε else fun _ => 0

theorem bubble_smooth (ε : ℝ) : ContDiff ℝ 1 (bubble ε) := by
  change ContDiff ℝ 1 (fun z => ε * (Complex.reCLM z * (1 - Complex.reCLM z)) *
    (Complex.imCLM z * (1 - Complex.imCLM z)))
  fun_prop

theorem potential_smooth (ε : ℝ) (c : Leaf) : ContDiff ℝ 1 (potential ε c) := by
  by_cases h : c = bubbleLeaf
  · simpa [potential, h] using bubble_smooth ε
  · simp [potential, h, contDiff_const]

theorem bubble_gradient (ε : ℝ) (z : ℂ) : gradient (bubble ε) z =
    ⟨ε * slope z.re * shape z.im, ε * shape z.re * slope z.im⟩ := by
  have dx := Complex.reCLM.hasFDerivAt (x := z)
  have dy := Complex.imCLM.hasFDerivAt (x := z)
  have derivative := ((dx.mul (dx.const_sub 1)).const_mul ε).mul (dy.mul (dy.const_sub 1))
  change HasFDerivAt (bubble ε) _ z at derivative
  apply Complex.ext <;>
    simp [gradient, derivative.fderiv, add_apply, smul_apply, smul_eq_mul, shape, slope] <;> ring

theorem potential_edge_zero (ε : ℝ) (c : Leaf) (z : ℂ)
    (h : z.re = (square c).left ∨ z.re = (square c).right ∨
      z.im = (square c).bottom ∨ z.im = (square c).top) : potential ε c z = 0 := by
  by_cases hc : c = bubbleLeaf
  · subst c
    norm_num [square, bubbleLeaf, oldSquare, Square.right, Square.top] at h
    rcases h with hx | hx | hy | hy <;> simp [potential, bubble, shape, *]
  · simp [potential, hc]

/-- Values coincide on each shared atomic edge, including its endpoints. -/
theorem potential_vertical (ε : ℝ) {a b : Leaf} (h : (square a).verticalFace (square b))
    (y : ℝ) : potential ε a ⟨(square a).right, y⟩ = potential ε b ⟨(square a).right, y⟩ := by
  rw [potential_edge_zero _ a _ (Or.inr (Or.inl rfl)),
    potential_edge_zero _ b _ (Or.inl h.1)]

theorem potential_horizontal (ε : ℝ) {a b : Leaf} (h : (square a).horizontalFace (square b))
    (x : ℝ) : potential ε a ⟨x, (square a).top⟩ = potential ε b ⟨x, (square a).top⟩ := by
  rw [potential_edge_zero _ a _ (Or.inr (Or.inr (Or.inr rfl))),
    potential_edge_zero _ b _ (Or.inr (Or.inr (Or.inl h.1)))]

theorem potential_outer_zero (ε : ℝ) (c : Leaf) (z : ℂ)
    (hc : z ∈ (square c).closed) (hz : z ∉ root.interior) : potential ε c z = 0 := by
  by_cases h : c = bubbleLeaf
  · subst c
    norm_num [square, bubbleLeaf, oldSquare, Square.closed, Square.right, Square.top,
      Complex.mem_reProdIm] at hc
    change ¬ ((0 < z.re ∧ z.re < 0+4) ∧ (0 < z.im ∧ z.im < 0+4)) at hz
    apply potential_edge_zero
    norm_num [square, bubbleLeaf, oldSquare, Square.right, Square.top]
    by_cases hx : z.re = 0
    · exact Or.inl hx
    by_cases hy : z.im = 0
    · exact Or.inr (Or.inr (Or.inl hy))
    exact (hz ⟨⟨lt_of_le_of_ne hc.1.1 (Ne.symm hx), by linarith [hc.1.2]⟩,
      ⟨lt_of_le_of_ne hc.2.1 (Ne.symm hy), by linarith [hc.2.2]⟩⟩).elim
  · simp [potential, h]

private theorem shape_sq_integral : (∫ x : ℝ in 0..1, shape x ^ 2) = 1/30 := by
  calc
    _ = ∫ x : ℝ in 0..1, x^2 + (-2) * x^3 + x^4 := by
      apply intervalIntegral.integral_congr
      intro x _
      dsimp [shape]
      ring
    _ = _ := by
      rw [intervalIntegral.integral_add, intervalIntegral.integral_add]
      · norm_num [intervalIntegral.integral_const_mul, integral_pow]
      all_goals apply Continuous.intervalIntegrable; fun_prop

private theorem slope_sq_integral : (∫ x : ℝ in 0..1, slope x ^ 2) = 1/3 := by
  calc
    _ = ∫ x : ℝ in 0..1, 1 + (-4) * x^1 + 4 * x^2 := by
      apply intervalIntegral.integral_congr
      intro x _
      dsimp [slope]
      ring
    _ = _ := by
      rw [intervalIntegral.integral_add, intervalIntegral.integral_add]
      · simp only [intervalIntegral.integral_const_mul, integral_pow,
          intervalIntegral.integral_const, smul_eq_mul]
        norm_num
      all_goals apply Continuous.intervalIntegrable; fun_prop

private theorem shape_cont : Continuous shape := by unfold shape; fun_prop
private theorem slope_cont : Continuous slope := by unfold slope; fun_prop

theorem bubble_energy (ε : ℝ) :
    (∫ z in (square bubbleLeaf).cell, ‖gradient (bubble ε) z‖ ^ 2) = ε^2/45 := by
  let s := square bubbleLeaf
  have part (g h : ℝ → ℝ) (hg : Continuous g) (hh : Continuous h) :
      IntegrableOn (fun z : ℂ => g z.re ^ 2 * h z.im ^ 2) s.cell :=
    s.integrable_cell (((hg.comp Complex.continuous_re).pow 2).mul
      ((hh.comp Complex.continuous_im).pow 2)).continuousOn
  have coeff (z : ℂ) : ‖gradient (bubble ε) z‖ ^ 2 =
      ε^2 * (slope z.re ^ 2 * shape z.im ^ 2 + shape z.re ^ 2 * slope z.im ^ 2) := by
    rw [bubble_gradient, Complex.sq_norm, Complex.normSq_apply]
    dsimp
    ring
  simp_rw [coeff]
  rw [integral_const_mul, integral_add (part slope shape slope_cont shape_cont)
    (part shape slope shape_cont slope_cont)]
  have sep (g h : ℝ → ℝ) : (∫ z in s.cell, g z.re ^ 2 * h z.im ^ 2) =
      (∫ x : ℝ in 0..1, g x ^ 2) * ∫ y : ℝ in 0..1, h y ^ 2 := by
    simpa [s, square, bubbleLeaf, oldSquare, Square.right, Square.top] using
      s.integral_separated (fun x => g x ^ 2) (fun y => h y ^ 2)
  change ε^2 * ((∫ z in s.cell, _) + ∫ z in s.cell, _) = _
  rw [sep, sep, shape_sq_integral, slope_sq_integral]
  ring

theorem bubble_orthogonal {t : Leaf → ℂ → ℂ} (ht : Admitted square t) (ε : ℝ) :
    (∫ z in (square bubbleLeaf).cell, dot (gradient (bubble ε) z) (t bubbleLeaf z)) = 0 := by
  rw [ht.test_cell bubbleLeaf (bubble_smooth ε)]
  simp [bubbleLeaf, square, oldSquare, Square.right, Square.top,
    verticalIntegral, horizontalIntegral, bubble, shape]

end

end Navier.HangingFaceFlux.FrozenTrace
