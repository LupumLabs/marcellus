import Navier.Analysis.ShearFourierSpace

/-! # Real fields on the signed Fourier lattice -/

namespace Navier.Shear.Nonlinear.Fourier

set_option autoImplicit false
noncomputable section

def reflect : Vec →ₗ[ℝ] Vec where
  toFun x := WithLp.toLp 2 (fun i => star (x i))
  map_add' x y := by ext i; simp
  map_smul' c x := by ext i; simp

theorem reflect_apply (x : Vec) (i : Fin 3) : reflect x i = star (x i) := rfl

theorem reflect_twice (x : Vec) : reflect (reflect x) = x := by
  ext i
  simp only [reflect_apply, star_star]

theorem reflect_smul (c : ℂ) (x : Vec) : reflect (c • x) = star c • reflect x := by
  ext i
  simp [reflect_apply]

theorem reflect_freq (k : K) : reflect (freq k) = freq k := by
  ext i
  fin_cases i <;> simp [freq, reflect_apply]

theorem wt_neg (k : K) : wt (-k) = wt k := by simp [wt, d]

variable {T : ℝ}

def Hermitian (x : Series T) : Prop := ∀ k t, reflect (x k t) = x (-k) t

theorem Hermitian.add {x y : Series T} (hx : Hermitian x) (hy : Hermitian y) :
    Hermitian (x + y) := by
  intro k t
  change reflect (x k t + y k t) = x (-k) t + y (-k) t
  rw [map_add, hx k t, hy k t]

theorem Hermitian.smul {x : Series T} (hx : Hermitian x) (c : ℝ) :
    Hermitian (c • x) := by
  intro k t
  change reflect (c • x k t) = c • x (-k) t
  rw [map_smul, hx k t]

theorem Hermitian.coeff_apply {x : Series T} (hx : Hermitian x) (k : K) (t) :
    reflect (coeff k x t) = coeff (-k) x t := by
  change reflect ((wt k)⁻¹ • x k t) = (wt (-k))⁻¹ • x (-k) t
  rw [map_smul, hx k t, wt_neg]

end
end Navier.Shear.Nonlinear.Fourier

/-- info: 'Navier.Shear.Nonlinear.Fourier.Hermitian.coeff_apply' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.Hermitian.coeff_apply
