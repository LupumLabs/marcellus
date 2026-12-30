import Max.Hypotheses.PolyMax.Offplane.Split.Chart

/-! # Checking the field and the planar Hessian with rational arithmetic

At a rational point with certified rational distances, two scalar sums
test the field. Three more sums give the planar Hessian. The vertical
field vanishes because all displacements are in the plane. These formulas
use the actual inverse-distance potential and its ambient derivatives.
-/

namespace Max.Hypotheses.PolyMax.Offplane.Split.Derivatives

open Challenge Electrostatics Finset Chart
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} (p : Fin n → Point) (q : Fin n → ℚ) (x : Point) (r : Fin n → ℚ)

def sites := embed ∘ p

def charges (i : Fin n) : ℝ := q i

def dx (i : Fin n) := (p i).1 - x.1

def dy (i : Fin n) := (p i).2 - x.2

def gx := ∑ i, q i * (dx p x i / r i ^ 3)

def gy := ∑ i, q i * (dy p x i / r i ^ 3)

def xx := ∑ i, q i * ((3 * dx p x i ^ 2 - r i ^ 2) / r i ^ 5)

def xy := ∑ i, q i * (3 * dx p x i * dy p x i / r i ^ 5)

def yy := ∑ i, q i * ((3 * dy p x i ^ 2 - r i ^ 2) / r i ^ 5)

variable {p x r}

theorem field_projection (h : Lengths p x r) (u : Space) :
    ⟪field (sites p) (charges q) (embed x),u⟫ =
      -(gx p q x r : ℝ) * u 0 - (gy p q x r : ℝ) * u 1 := by
  unfold field weight gx gy sites charges
  push_cast
  simp only [sum_inner,real_inner_smul_left,Function.comp_apply,linear,length h,← sum_neg_distrib,
    sum_mul,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  unfold dx dy
  push_cast
  ring

variable {q}

theorem equilibrium (h : Lengths p x r) (hx : gx p q x r = 0) (hy : gy p q x r = 0) :
    embed x ∈ equilibria (charges q) (sites p) := by
  refine mem_iff.mpr ⟨away h,(inner_self_eq_zero (𝕜 := ℝ)).mp ?_⟩
  rw [field_projection q h,hx,hy]
  simp

private theorem component (q x y u v r : ℝ) (hr : 0 < r) :
    3 * (q / r ^ 5 * (-x * u + -y * v) ^ 2) - q / r ^ 3 * (u ^ 2 + v ^ 2) =
      q * ((3 * x ^ 2 - r ^ 2) / r ^ 5) * u ^ 2 +
      q * (3 * x * y / r ^ 5) * (2 * u * v) +
      q * ((3 * y ^ 2 - r ^ 2) / r ^ 5) * v ^ 2 := by
  field_simp
  ring

theorem hessian (q : Fin n → ℚ) (h : Lengths p x r) {u : Space} (hu : ⟪normal,u⟫ = 0) :
    iteratedFDeriv ℝ 2 (potential (charges q) (sites p)) (embed x) ![u,u] =
      (xx p q x r : ℝ) * u 0 ^ 2 + (xy p q x r : ℝ) * (2 * u 0 * u 1) +
        (yy p q x r : ℝ) * u 1 ^ 2 := by
  rw [vertical] at hu
  rw [hessian_self (p := sites p) (away h),norm_sq,hu,zero_pow (by decide : 2 ≠ 0),add_zero]
  unfold xx xy yy weight sites charges
  push_cast
  simp only [Function.comp_apply,linear,length h,mul_sum,sum_mul,← sum_sub_distrib,
    ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have hr : 0 < (r i : ℝ) := by exact_mod_cast (h i).1
  simpa only [dx,dy,Rat.cast_sub,neg_sub] using
    component (q i) (dx p x i) (dy p x i) (u 0) (u 1) (r i) hr

end
end Max.Hypotheses.PolyMax.Offplane.Split.Derivatives
