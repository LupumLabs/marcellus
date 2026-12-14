import Max.Hypotheses.Electrostatics.KernelSphereEnergyLayers

/-! # The low moment density and its product with an outer annihilator -/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel

set_option autoImplicit false
noncomputable section

open MeasureTheory Module Finset SphereEnergy

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {m L d : ℕ}

private theorem product_pair {F h : V → ℝ} (hF : F ∈ space V d) (hh : h ∈ space V L)
    (bF : ∀ z, ‖z‖ = 1 → 0 ≤ F z ∧ F z ≤ 1) :
    Band.pair (F*h) (F*h) ≤ Band.pair h (F*h) := by
  have integrable {n : ℕ} {f : V → ℝ} (hf : f ∈ space V n) :
      Integrable (fun z => f z.val) (volume : Measure V).toSphere :=
    ((continuous_of_mem hf).comp continuous_subtype_val).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hp := mul_mem hF hh
  simp only [Band.pair, average_eq, smul_eq_mul]
  refine mul_le_mul_of_nonneg_left (integral_mono (integrable (mul_mem hp hp))
    (integrable (mul_mem hh hp)) ?_) (by positivity)
  intro z
  simp only [Pi.mul_apply]
  obtain ⟨lo, hi⟩ := bF z.val (by simp)
  linarith only [mul_nonneg (mul_nonneg lo (sub_nonneg.mpr hi)) (sq_nonneg (h z.val))]

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {x : κ → UnitNode V} {y : ι → UnitNode V} {w : κ → ℝ} {v : ι → ℝ}
  {T : (V → ℝ) →ₗ[ℝ] (V → ℝ)} {r : ℝ}

/-- The low moment density is uniformly bounded. Multiplication by a bounded
outer annihilator gains the square root of the radial attenuation. -/
theorem sphere_energy (dim : finrank ℝ V = 3) (rad : Radial T r m)
    (layers : Multipliers T r (2*m))
    (rule : Rule x y w v T (2*m)) (hw : ∀ i, 0 ≤ w i) (hv : ∀ i, 0 ≤ v i)
    (hb : L+d ≤ 2*m/3) {F : V → ℝ} (hF : F ∈ space V d)
    (bF : ∀ z, ‖z‖ = 1 → 0 ≤ F z ∧ F z ≤ 1) (zero : ∀ i, F (x i).val = 0) :
    ∃ h ∈ space V L, √(Band.pair h h) ≤ 4 ∧
      (∀ f ∈ space V L, Band.pair h f = evaluate x w f) ∧
      √(Band.pair (F*h) (F*h)) ≤ 3 * √(r^L) := by
  have energy := kernel_layers dim rad layers rule hw hv
  have hL : L ≤ 2*m := by omega
  have hD : L+d ≤ 2*m := by omega
  obtain ⟨h, hh, eq⟩ : ∃ h, ∃ hh : h ∈ space V L, restrict hh = moment dim x w L := by
    obtain ⟨_, h, hh, e⟩ := moment dim x w L
    exact ⟨h, hh, Subtype.ext e⟩
  refine ⟨h, hh, ?_, ?_, ?_⟩
  · have bound := low_norm energy rad.radius.2 (show L ≤ 2*m/3 by omega)
      (modes_norm_zero dim rad rule hw hv) (fun i hi j hj =>
        modes_orth dim x w ((mem_Icc.mp hi).2.trans hL) ((mem_Icc.mp hj).2.trans hL))
    rw [modes_sum dim x w hL, ← eq] at bound
    rw [← norm_restrict hh]
    exact (show ‖restrict hh‖ ≤ √10 from bound).trans (by norm_num [Real.sqrt_le_iff])
  · intro f hf
    rw [← inner_restrict hh hf, eq, inner_moment]
    rfl
  · have hp : F*h ∈ space V (L+d) := mono (by omega) (mul_mem hF hh)
    rw [← norm_restrict (mono hD hp)]
    apply product_decay energy rad.radius.2 (Nat.le_add_right L d) hb (fun i hi j hj =>
      modes_orth dim x w ((mem_Icc.mp hi).2.trans hD) ((mem_Icc.mp hj).2.trans hD))
    · rw [modes_sum dim x w hL, ← eq, ← real_inner_self_eq_norm_sq]
      exact product_pair hF hh bF
    · rw [modes_sum dim x w hD]
      change inner ℝ (moment dim x w (L+d)) (restrict hp) = 0
      rw [inner_moment]
      simp [restrict, zero]

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel
