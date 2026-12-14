import Max.Hypotheses.Electrostatics.KernelLatitude

/-! # Homogeneous moment tests on the physical shells -/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Planes

set_option autoImplicit false
noncomputable section

open Finset Module NormedSpace
open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {ι κ : Type*} [Fintype ι] [Fintype κ]
  {x : κ → UnitNode V} {y : ι → UnitNode V} {w : κ → ℝ} {v : ι → ℝ}
  {r : ℝ} {D : ℕ}

def shell (x : κ → UnitNode V) (w : κ → ℝ) (r : ℝ) : (V → ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∑ i, w i * f (r • (x i).val)
  map_add' _ _ := by simp [mul_add, sum_add_distrib]
  map_smul' _ _ := by simp [mul_left_comm, mul_sum]

def height (l : V) : V → ℝ := fun z => ⟪l,z⟫

theorem shell_one (x : κ → UnitNode V) (w : κ → ℝ) (r : ℝ) :
    shell x w r 1 = ∑ i, w i := by simp [shell]

private theorem shell_pow (x : κ → UnitNode V) (w : κ → ℝ) (r : ℝ)
    (a : UnitNode V) (c : ℝ) (k : ℕ) :
    shell x w r (height (c • a.val) ^ k) =
      (c*r)^k * evaluate x w (fun z => ⟪a.val,z⟫^k) := by
  simp only [shell, LinearMap.coe_mk, AddHom.coe_mk, evaluate, height,
    Pi.pow_apply, real_inner_smul_left, real_inner_smul_right, mul_sum]
  exact sum_congr rfl fun i _ => by ring

private theorem split₂ (x : κ → UnitNode V) (w : κ → ℝ) (a : UnitNode V) :
    evaluate x w (fun z => 3*⟪a.val,z⟫^2-1) =
      3*evaluate x w (fun z => ⟪a.val,z⟫^2) - ∑ i, w i := by
  simp only [evaluate, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by ring

private theorem split₃ (x : κ → UnitNode V) (w : κ → ℝ) (a : UnitNode V) :
    evaluate x w (fun z => 5*⟪a.val,z⟫^3-3*⟪a.val,z⟫) =
      5*evaluate x w (fun z => ⟪a.val,z⟫^3) - 3*evaluate x w (fun z => ⟪a.val,z⟫) := by
  simp only [evaluate, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by ring

private theorem split₄ (x : κ → UnitNode V) (w : κ → ℝ) (a : UnitNode V) :
    evaluate x w (fun z => 35*⟪a.val,z⟫^4-30*⟪a.val,z⟫^2+3) =
      35*evaluate x w (fun z => ⟪a.val,z⟫^4) - 30*evaluate x w (fun z => ⟪a.val,z⟫^2) +
      3*∑ i, w i := by
  simp only [evaluate, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

theorem moments (mom : TwoRadius x y w v r D) (dim : finrank ℝ V = 3)
    (budget : 4 ≤ D) (l : V) :
    let O := shell x w 1
    let I := shell y v r
    let M := O + I
    let S := O + r^2 • I
    let X := height l
    let N := ‖l‖^2
    M X = 0 ∧ M (X^2) = N*((O 1+r^2*I 1)/3) ∧
      5*M (X^3) = 3*N*S X ∧
      35*M (X^4) - 30*N*S (X^2) + 3*N^2*(O 1+r^4*I 1) = 0 := by
  obtain ⟨a,c,h⟩ : ∃ (a : UnitNode V) (c : ℝ), l = c • a.val := by
    by_cases hz : l = 0
    · exact ⟨⟨Rotation.basis dim 0, (Rotation.basis dim).orthonormal.1 0⟩, 0, by simp [hz]⟩
    exact ⟨⟨NormedSpace.normalize l, norm_normalize hz⟩, ‖l‖, (norm_smul_normalize l).symm⟩
  rw [h]
  have m₁ := mom.balance 0 (by omega) _ (Latitude.one dim a)
  have m₂ := mom.balance 1 (by omega) _ (Latitude.two dim a)
  have m₃ := mom.balance 2 (by omega) _ (Latitude.three dim a)
  have m₄ := mom.balance 3 (by omega) _ (Latitude.four dim a)
  rw [split₂, split₂] at m₂
  rw [split₃, split₃] at m₃
  rw [split₄, split₄] at m₄
  have first (z : κ → UnitNode V) (u : κ → ℝ) (s : ℝ) :
      shell z u s (height (c • a.val)) = (c*s)*evaluate z u (fun t => ⟪a.val,t⟫) := by
    simpa using shell_pow z u s a c 1
  have second : shell y v r (height (c • a.val)) = (c*r)*evaluate y v (fun t => ⟪a.val,t⟫) := by
    simpa using shell_pow y v r a c 1
  simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, shell_one, shell_pow,
    first, second, norm_smul, Real.norm_eq_abs, a.property, mul_one, sq_abs]
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination c*m₁
  · linear_combination c^2/3*m₂
  · linear_combination c^3*m₃
  · linear_combination c^4*m₄

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Planes
