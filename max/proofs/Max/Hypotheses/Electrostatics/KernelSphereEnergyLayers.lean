import Max.Hypotheses.Electrostatics.KernelSphereEnergyMoments
import Max.Hypotheses.Electrostatics.KernelSphereEnergyRows
import Max.Hypotheses.Electrostatics.KernelEnergyProduct

/-! # Spherical realization of the energy estimates -/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.SphereEnergy

set_option autoImplicit false
noncomputable section

open MeasureTheory Module Finset

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {m n b : ℕ}

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {x : κ → UnitNode V} {y : ι → UnitNode V} {w : κ → ℝ} {v : ι → ℝ}
  {T : (V → ℝ) →ₗ[ℝ] (V → ℝ)} {r : ℝ}

def one (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] (n : ℕ) :
    restrictions V n := restrict (const_mem 1)

theorem inner_one (dim : finrank ℝ V = 3) (n : ℕ) :
    inner ℝ (one V n) (one V n) = 1 := by
  haveI : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  haveI : NeZero (volume : Measure V).toSphere := ⟨Measure.toSphere_ne_zero _⟩
  simp only [one, inner_restrict, Band.pair, mul_one, average_const]

theorem modes_zero (dim : finrank ℝ V = 3) (x : κ → UnitNode V) (w : κ → ℝ) (b : ℕ) :
    modes dim x w b 0 = (∑ i, w i) • one V b := by
  have eq (u : UnitNode V) : kernel dim 0 u = one V 0 := by
    apply ext_inner_right ℝ
    rintro ⟨_, a, ha, rfl⟩
    rw [space, pow_zero] at ha
    obtain ⟨c, rfl⟩ := Submodule.mem_one.mp ha
    simp only [Algebra.algebraMap_eq_smul_one, map_smul]
    change inner ℝ (kernel dim 0 u) (c • one V 0) = inner ℝ (one V 0) (c • one V 0)
    rw [real_inner_smul_right, real_inner_smul_right, inner_one dim, reproduce]
    rfl
  rw [modes, dif_pos (Nat.zero_le _), step, moment]
  simp only [eq, ← sum_smul, map_smul]
  rfl

theorem op_one (dim : finrank ℝ V = 3) (m : ℕ) :
    op dim m (one V (2*m)) = one V (2*m) := by
  apply Subtype.ext
  funext x
  rw [op_val]
  have e : inner ℝ (square dim m x) (one V (2*m)) =
      inner ℝ (kernel dim m x) (kernel dim m x) := by
    change (⨍ z, ((kernel dim m x).val ⟨z.val, by simp⟩ *
      (kernel dim m x).val ⟨z.val, by simp⟩) * 1 ∂(volume : Measure V).toSphere) = _
    simp only [mul_one]
    rfl
  rw [e, reproduce, diagonal, inv_mul_cancel₀ (by positivity)]
  rfl

theorem rule_mass (dim : finrank ℝ V = 3) (rad : Radial T r m)
    (rule : Rule x y w v T (2*m)) : (∑ i, w i) + (∑ i, v i) = 1 := by
  haveI : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  haveI : NeZero (volume : Measure V).toSphere := ⟨Measure.toSphere_ne_zero _⟩
  simpa [rad.one, average_const] using rule 1 (const_mem 1)

theorem modes_mixed (dim : finrank ℝ V = 3) (m : ℕ)
    (x : κ → UnitNode V) (y : ι → UnitNode V)
    (hw : ∀ i, 0 ≤ w i) (hv : ∀ i, 0 ≤ v i) :
    0 ≤ inner ℝ (∑ i ∈ Icc 0 (2*m), modes dim x w (2*m) i)
      (op dim m (∑ i ∈ Icc 0 (2*m), modes dim y v (2*m) i)) := by
  rw [modes_sum dim x w le_rfl, modes_sum dim y v le_rfl]
  change 0 ≤ inner ℝ (moment dim x w (2*m)) (op dim m (moment dim y v (2*m)))
  rw [inner_moment, moment, map_sum]
  refine sum_nonneg fun i _ => mul_nonneg (hw i) ?_
  simp only [map_smul, op_kernel, Submodule.coe_sum, Finset.sum_apply,
    Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul]
  exact sum_nonneg fun j _ => mul_nonneg (hv j) (mul_nonneg (by positivity) (mul_self_nonneg _))

theorem kernel_layers (dim : finrank ℝ V = 3) (rad : Radial T r m)
    (layers : Multipliers T r (2*m))
    (rule : Rule x y w v T (2*m)) (hw : ∀ i, 0 ≤ w i) (hv : ∀ i, 0 ≤ v i) :
    KernelLayers m r (∑ i, w i) (modes dim x w (2*m)) (modes dim y v (2*m)) (op dim m) where
  radius := rad.radius.1.le
  balance _ h := modes_balance dim layers rule h
  constant := by
    rw [modes_zero, modes_zero, map_smul, op_one, real_inner_smul_left, real_inner_smul_right,
      inner_one dim, mul_one, eq_sub_of_add_eq' (rule_mass dim rad rule)]
  mixed := modes_mixed dim m x y hw hv
  orthogonal _ hi _ hj ne := modes_op_orth dim x w y v hi hj ne
  rows i hi := by
    have h := (mem_Icc.mp hi).2
    rw [modes, dif_pos h]
    exact op_rows dim h _

theorem modes_norm_zero (dim : finrank ℝ V = 3) (rad : Radial T r m)
    (rule : Rule x y w v T (2*m)) (hw : ∀ i, 0 ≤ w i) (hv : ∀ i, 0 ≤ v i) :
    ‖modes dim x w (2*m) 0‖ ≤ 1 := by
  have eq : ‖one V (2*m)‖ = 1 := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, inner_one dim,
      Real.sqrt_one]
  rw [modes_zero, norm_smul, eq, mul_one, Real.norm_eq_abs,
    abs_of_nonneg (sum_nonneg fun i _ => hw i)]
  exact (le_add_of_nonneg_right (sum_nonneg fun i _ => hv i)).trans_eq (rule_mass dim rad rule)

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.SphereEnergy
