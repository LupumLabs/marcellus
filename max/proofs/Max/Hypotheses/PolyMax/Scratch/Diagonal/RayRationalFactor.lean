import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayRationalFrame

/-! # Removing the small radial coordinate from the Coulomb error

Write a=(x−pⱼ)/hⱼ and λ=t/hⱼ. Even when pⱼ coincides with the chosen
anchor, one fixed unit vector c gives a=c+λ(θ−3c), θ=(x−pᵢ)/t.
Then 1−‖a‖²=λ V with V polynomial in bounded coordinates. All identities
remain true on the open half-space t>0, without nearest-site conditions.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayRationalFactor

open RayRationalFrame Finset
set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {x : Space} {f : Chart n}

def unit (a b : Space) : Space :=
  if a = b then EuclideanSpace.single 0 (1:ℝ) else (dist a b)⁻¹ • (a-b)

theorem norm_unit (a b : Space) : ‖unit a b‖ = 1 := by
  unfold unit
  split
  · simp
  next ne =>
    rw [norm_smul,Real.norm_of_nonneg (by positivity),← dist_eq_norm,
      inv_mul_cancel₀ (dist_ne_zero.mpr ne)]

theorem unit_le (a b : Space) (k : Fin 3) : |unit a b k| ≤ 1 := by
  rw [← Real.norm_eq_abs]
  exact (PiLp.norm_apply_le _ k).trans_eq (norm_unit a b)

theorem length_unit (a b : Space) (k : Fin 3) :
    dist a b * unit a b k = (a-b) k := by
  by_cases eq : a = b
  · simp [eq]
  rw [unit,if_neg eq,PiLp.smul_apply,smul_eq_mul,mul_inv_cancel_left₀ (dist_ne_zero.mpr eq)]

def delta (p : Fin n → Space) (f : Chart n) (j : Fin n) (k : Fin 3) (x : Space) :=
  angle p f k x - 3*unit (p f.1) (p j) k

def coord (p : Fin n → Space) (f : Chart n) (j : Fin n) (k : Fin 3) (x : Space) :=
  unit (p f.1) (p j) k + RayRationalFrame.scale p f j x * delta p f j k x

def factor (p : Fin n → Space) (f : Chart n) (j : Fin n) (x : Space) :=
  -∑ k, delta p f j k x * (unit (p f.1) (p j) k + coord p f j k x)

theorem coordinate (pos : 0 < height p f x) (j : Fin n) (k : Fin 3) :
    coord p f j k x = (x-p j) k / lengthAt p f j x := by
  have lp := length_pos pos j
  rw [coord,RayRationalFrame.scale,delta,angle]
  field_simp
  rw [lengthAt]
  have one : (x-p j) k = (x-p f.1) k + (p f.1-p j) k := by
    rw [← PiLp.add_apply,sub_add_sub_cancel]
  rw [one,← length_unit (p f.1) (p j) k]
  ring

theorem defect_eq (pos : 0 < height p f x) (j : Fin n) :
    defect p f j x = 1 - ∑ k, coord p f j k x ^ 2 := by
  simp only [coordinate pos,div_pow,← Finset.sum_div,defect]
  rw [dist_eq_norm,EuclideanSpace.real_norm_sq_eq]

theorem extract (pos : 0 < height p f x) (j : Fin n) :
    defect p f j x = RayRationalFrame.scale p f j x * factor p f j x := by
  have total : ∑ k, unit (p f.1) (p j) k ^ 2 = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq,norm_unit,one_pow]
  rw [defect_eq pos,← total,← Finset.sum_sub_distrib,factor,mul_neg,Finset.mul_sum,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [coord]
  ring

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayRationalFactor
