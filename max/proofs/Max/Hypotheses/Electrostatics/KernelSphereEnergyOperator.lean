import Max.Hypotheses.Electrostatics.KernelSphereEnergyCore

/-! # The squared projection kernel preserves harmonic layers -/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.SphereEnergy

set_option autoImplicit false
noncomputable section

open MeasureTheory Module Finset

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {m n b : ℕ}

def square (dim : finrank ℝ V = 3) (m : ℕ) (x : UnitNode V) : restrictions V (2*m) :=
  up (by omega) (product (kernel dim m x) (kernel dim m x))

def row (a b : restrictions V m) : restrictions V (2*m) :=
  up (by omega) (product a b)

private def matrix (a : OrthonormalBasis (Fin ((m+1)^2)) ℝ (restrictions V m)) :
    Module.End ℝ (restrictions V (2*m)) :=
  ∑ i, ∑ j, (innerₛₗ ℝ (row (a i) (a j))).smulRight (row (a i) (a j))

def op (dim : finrank ℝ V = 3) (m : ℕ) : Module.End ℝ (restrictions V (2*m)) :=
  (((m : ℝ)+1)^2)⁻¹ • matrix (basis dim m)

private theorem matrix_apply (a : OrthonormalBasis (Fin ((m+1)^2)) ℝ (restrictions V m))
    (f : restrictions V (2*m)) :
    matrix a f = ∑ i, ∑ j, inner ℝ (row (a i) (a j)) f • row (a i) (a j) := by
  simp only [matrix, LinearMap.sum_apply, LinearMap.smulRight_apply]
  rfl

private theorem matrix_val (dim : finrank ℝ V = 3)
    (a : OrthonormalBasis (Fin ((m+1)^2)) ℝ (restrictions V m))
    (f : restrictions V (2*m)) (x : UnitNode V) :
    (matrix a f).val x = inner ℝ (square dim m x) f := by
  have eq : square dim m x =
      ∑ i, ∑ j, ((a i).val x * (a j).val x) • row (a i) (a j) := by
    apply Subtype.ext
    funext y
    change (kernel dim m x).val y * (kernel dim m x).val y = _
    rw [kernel_eq dim x a]
    simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul_of_tower,
      Pi.smul_apply, smul_eq_mul, sum_mul, mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    change _ = _ * ((a i).val y * (a j).val y)
    ring
  rw [eq, matrix_apply]
  simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul_of_tower,
    Pi.smul_apply, smul_eq_mul, sum_inner, real_inner_smul_left]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  exact mul_comm _ _

theorem op_val (dim : finrank ℝ V = 3) (f : restrictions V (2*m)) (x : UnitNode V) :
    (op dim m f).val x = (((m : ℝ)+1)^2)⁻¹ * inner ℝ (square dim m x) f := by
  rw [← matrix_val dim (basis dim m)]
  rfl

theorem op_self (dim : finrank ℝ V = 3) (f g : restrictions V (2*m)) :
    inner ℝ (op dim m f) g = inner ℝ f (op dim m g) := by
  simp only [op, LinearMap.smul_apply, matrix_apply, real_inner_smul_left,
    real_inner_smul_right, sum_inner, inner_sum]
  congr 1
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [real_inner_comm f, mul_comm]

theorem op_matrix (dim : finrank ℝ V = 3)
    (a : OrthonormalBasis (Fin ((m+1)^2)) ℝ (restrictions V m))
    (f : restrictions V (2*m)) :
    ((m : ℝ)+1)^2 * inner ℝ f (op dim m f) =
      ∑ i, ∑ j, inner ℝ (row (a i) (a j)) f ^ 2 := by
  have eq : ((m : ℝ)+1)^2 • op dim m f = matrix a f := by
    apply Subtype.ext
    funext x
    change ((m : ℝ)+1)^2 * (op dim m f).val x = _
    rw [op_val, matrix_val dim, mul_inv_cancel_left₀ (by positivity)]
  rw [← real_inner_smul_right, eq, matrix_apply]
  simp only [inner_sum, real_inner_smul_right]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [sq (inner ℝ _ _), real_inner_comm f]

theorem op_kernel (dim : finrank ℝ V = 3) (m : ℕ) (x : UnitNode V) :
    op dim m (kernel dim (2*m) x) = (((m : ℝ)+1)^2)⁻¹ • square dim m x := by
  apply ext_inner_right ℝ
  intro f
  rw [op_self, reproduce, op_val, real_inner_smul_left]

def cut (dim : finrank ℝ V = 3) (h : n ≤ b) (g : restrictions V b) : restrictions V n :=
  ∑ i, inner ℝ (up h (basis dim n i)) g • basis dim n i

theorem inner_cut (dim : finrank ℝ V = 3) (h : n ≤ b) (f : restrictions V n)
    (g : restrictions V b) : inner ℝ f (cut dim h g) = inner ℝ (up h f) g := by
  have eq := congrArg (fun u => inner ℝ (up h u) g) ((basis dim n).sum_repr' f)
  simp only [map_sum, map_smul, sum_inner, real_inner_smul_left] at eq
  rw [← eq]
  simp only [cut, inner_sum, real_inner_smul_right]
  refine sum_congr rfl fun i _ => ?_
  rw [real_inner_comm f, mul_comm]

/-- A reflection interchanges the two centers in the convolution. -/
theorem op_up_kernel (dim : finrank ℝ V = 3) (h : n ≤ 2*m) (x : UnitNode V) :
    op dim m (up h (kernel dim n x)) =
      (((m : ℝ)+1)^2)⁻¹ • up h (cut dim h (square dim m x)) := by
  apply Subtype.ext
  funext y
  change _ = (((m : ℝ)+1)^2)⁻¹ * (cut dim h (square dim m x)).val y
  rw [op_val, ← reproduce dim y, inner_cut, real_inner_comm (square dim m x)]
  let T := (ℝ ∙ (y.val - x.val))ᗮ.reflection
  have hy : T y.val = x.val := Submodule.reflection_sub (y.property.trans x.property.symm)
  have hx : T x.val = y.val := by rw [← hy]; exact Submodule.reflection_reflection _ _
  have hs : turn T (square dim m y) = square dim m x := by
    change up (show m+m ≤ 2*m by omega)
      (product (turn T (kernel dim m y)) (turn T (kernel dim m y))) = _
    rw [turn_kernel dim T y x hx]
    rfl
  have hk : turn T (up h (kernel dim n x)) = up h (kernel dim n y) :=
    congrArg (up h) (turn_kernel dim T x y hy n)
  rw [inner_turn T (square dim m y), hs, hk]

theorem op_orth (dim : finrank ℝ V = 3) (h : n ≤ 2*m)
    (g : restrictions V (2*m)) (orth : ∀ a, inner ℝ (up h a) g = 0)
    (f : restrictions V n) : inner ℝ (up h f) (op dim m g) = 0 := by
  have zero : cut dim h (op dim m g) = 0 := by
    apply Subtype.ext
    funext x
    rw [← reproduce dim x, inner_cut, ← op_self, op_up_kernel,
      real_inner_smul_left, orth, mul_zero]
    rfl
  rw [← inner_cut dim, zero, inner_zero_right]

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.SphereEnergy
