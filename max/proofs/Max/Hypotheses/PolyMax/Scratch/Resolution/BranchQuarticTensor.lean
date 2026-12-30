import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchHarmonicPeak

/-! # The harmonic fourth-order form of a collection of sources

The atom is the cubic coefficient of (u+t w)/‖u+t w‖³ for a unit u.
Its contraction against a fourth vector is symmetric and trace free.
Use arbitrary signed weights throughout, allowing normalization at
either sign of a peak.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchQuarticTensor

open Finset BranchBinarySlice BranchHarmonicPeak BranchHarmonicCubic
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ}

/-- The degree-three vector coefficient, before summation. -/
def atom (u w : Space) :=
  ((15/2)*⟪u,w⟫*‖w‖^2 - (35/2)*⟪u,w⟫^3) • u +
    ((15/2)*⟪u,w⟫^2 - (3/2)*‖w‖^2) • w

/-- Real fourth-order tensor of one source. -/
def piece (u a b c d : Space) :=
  -(35/2)*⟪u,a⟫*⟪u,b⟫*⟪u,c⟫*⟪u,d⟫ +
    (5/2)*(⟪a,b⟫*⟪u,c⟫*⟪u,d⟫ + ⟪a,c⟫*⟪u,b⟫*⟪u,d⟫ + ⟪a,d⟫*⟪u,b⟫*⟪u,c⟫ +
      ⟪b,c⟫*⟪u,a⟫*⟪u,d⟫ + ⟪b,d⟫*⟪u,a⟫*⟪u,c⟫ + ⟪c,d⟫*⟪u,a⟫*⟪u,b⟫) -
    (1/2)*(⟪a,b⟫*⟪c,d⟫ + ⟪a,c⟫*⟪b,d⟫ + ⟪a,d⟫*⟪b,c⟫)

theorem contract (u a w : Space) : ⟪a,atom u w⟫ = piece u a w w w := by
  simp only [atom,piece,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
    real_inner_comm u a]
  ring

private theorem product (v w : Space) : ∑ j, v j * w j = ⟪v,w⟫ := by
  rw [real_inner_comm]
  simp [PiLp.inner_apply]

theorem trace_atom {u : Space} (one : ‖u‖ = 1) (v w : Space) :
    ∑ j, piece u (basis j) (basis j) v w = 0 := by
  have eq (j) : piece u (basis j) (basis j) v w =
      (u j * u j) * (-(35/2)*⟪u,v⟫*⟪u,w⟫ + (5/2)*⟪v,w⟫) +
      ((5/2)*⟪u,v⟫*⟪u,w⟫ - (1/2)*⟪v,w⟫) +
      (u j * v j) * (5*⟪u,w⟫) + (u j * w j) * (5*⟪u,v⟫) - v j * w j := by
    rw [piece,real_inner_self_eq_norm_sq,unit,real_inner_comm (basis j) u]
    simp only [basis_inner]
    ring
  simp only [eq,sum_add_distrib,sum_sub_distrib,← sum_mul,product,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,real_inner_self_eq_norm_sq,one]
  ring

variable (u : Fin n → Space) (b : Fin n → ℝ)

/-- Weights contain the charges, inverse fifth powers and a common scalar. -/
def form (v w x y : Space) := ∑ i, b i * piece (u i) v w x y

def quart (v : Space) := form u b v v v v

theorem projection (v w : Space) :
    ⟪v,∑ i, b i • atom (u i) w⟫ = form u b v w w w := by
  simp only [inner_sum,real_inner_smul_right,contract,form]

theorem trace (one : ∀ i, ‖u i‖ = 1) (v w : Space) :
    ∑ j, form u b (basis j) (basis j) v w = 0 := by
  rw [show (fun j => form u b (basis j) (basis j) v w) =
    fun j => ∑ i, b i * piece (u i) (basis j) (basis j) v w from rfl]
  rw [sum_comm]
  simp only [← mul_sum,trace_atom (one _),mul_zero,sum_const_zero]

theorem swap₁ (v w x y : Space) : form u b v w x y = form u b w v x y := by
  unfold form
  apply sum_congr rfl
  intro i _
  simp only [piece,real_inner_comm v w]
  ring

theorem swap₂ (v w x y : Space) : form u b v w x y = form u b v x w y := by
  unfold form
  apply sum_congr rfl
  intro i _
  simp only [piece,real_inner_comm w x]
  ring

theorem swap₃ (v w x y : Space) : form u b v w x y = form u b v w y x := by
  unfold form
  apply sum_congr rfl
  intro i _
  simp only [piece,real_inner_comm x y]
  ring

theorem mix₁ (v w x y z : Space) (s t : ℝ) :
    form u b (s • v + t • w) x y z = s * form u b v x y z + t * form u b w x y z := by
  simp only [form,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp only [piece,inner_add_right,inner_add_left,real_inner_smul_left,real_inner_smul_right]
  ring

theorem mix₂ (v w x y z : Space) (s t : ℝ) :
    form u b x (s • v + t • w) y z = s * form u b x v y z + t * form u b x w y z := by
  rw [swap₁,mix₁,swap₁ u b v,swap₁ u b w]

theorem mix₃ (v w x y z : Space) (s t : ℝ) :
    form u b x y (s • v + t • w) z = s * form u b x y v z + t * form u b x y w z := by
  rw [swap₂,mix₂,swap₂ u b x v,swap₂ u b x w]

theorem mix₄ (v w x y z : Space) (s t : ℝ) :
    form u b x y z (s • v + t • w) = s * form u b x y z v + t * form u b x y z w := by
  rw [swap₃,mix₃,swap₃ u b x y v,swap₃ u b x y w]

theorem scale (v : Space) (t : ℝ) : quart u b (t • v) = t^4 * quart u b v := by
  simp only [quart,form,mul_sum]
  apply sum_congr rfl
  intro i _
  simp only [piece,real_inner_smul_left,real_inner_smul_right]
  ring

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchQuarticTensor
