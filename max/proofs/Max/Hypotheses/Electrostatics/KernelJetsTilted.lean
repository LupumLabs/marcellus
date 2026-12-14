import Max.Hypotheses.Electrostatics.KernelJetsMeridian
import Max.Hypotheses.Electrostatics.KernelJetsCubicBand

/-! # A repeated tilted plane separates the two certificates

The same tilted great circle occurs with arbitrary multiplicity. At
multiplicity two it supplies a singular zero off both meridians.
-/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Meridian

set_option autoImplicit false
noncomputable section

open JetControl Cubic
open scoped RealInnerProductSpace

def tilt : Ambient → ℝ := (3:ℝ) • coord 2 - coord 0

theorem tilt_mem : tilt ∈ space Ambient 1 :=
  Submodule.sub_mem _ (Submodule.smul_mem _ _ (coord_mem 2)) (coord_mem 0)

theorem tilt_pow_mem (k : ℕ) : tilt ^ k ∈ space Ambient k := by
  simpa only [one_mul] using pow_mem tilt_mem k

theorem tilt_strip (k : ℕ) (u : UnitNode Ambient) (zero : (tilt ^ k) u.val = 0) :
    u.val 2 ^ 2 ≤ 1/10 := by
  rw [Pi.pow_apply] at zero
  have eq : 3 * u.val 2 - u.val 0 = 0 := by
    change tilt u.val = 0
    by_contra ne
    exact pow_ne_zero k ne zero
  have h := sphere_eq u
  rw [← sub_eq_zero.mp eq] at h
  nlinarith [sq_nonneg (u.val 1)]

theorem tilted_powers {ι κ : Type*} [Fintype ι] [Fintype κ]
    {x : κ → UnitNode Ambient} {y : ι → UnitNode Ambient}
    {w : κ → ℝ} {v : ι → ℝ} {r : ℝ} {D : ℕ}
    (mom : TwoRadius x y w v r D) (budget : 6 ≤ D) (k : ℕ)
    (outer : ∀ i, 0 < w i → (xy * tilt ^ k) (x i).val = 0) :
    ∃ i, 0 < v i ∧ firstJet y (2+k) (restrict (mul_mem xy_mem (tilt_pow_mem k))) i ≠ 0 :=
  detection mom budget (tilt_pow_mem k) (tilt_strip k) outer

private theorem square_jet {F : Ambient → ℝ} (hF : F ∈ space Ambient 1)
    (u : UnitNode Ambient) (zero : F u.val = 0) :
    firstJet (fun _ : Unit => u) 4 (restrict (mul_mem xy_mem (pow_mem hF 2))) () = 0 := by
  refine Prod.ext ?_ (LinearMap.ext fun v => ?_)
  · change (xy * F ^ 2) u.val = 0
    simp [zero]
  · rw [(firstJet_restrict (fun _ : Unit => u) (mul_mem xy_mem (pow_mem hF 2)) () v).2]
    change fderiv ℝ (xy * F ^ 2) u.val v.val = 0
    rw [d_xy_mul (pow_mem hF 2), sq F, fderiv_mul (Rotation.differentiable hF _)
      (Rotation.differentiable hF _)]
    simp [zero]

theorem repeated_jet (u : UnitNode Ambient) (zero : tilt u.val = 0) :
    firstJet (fun _ : Unit => u) 4 (restrict (mul_mem xy_mem (tilt_pow_mem 2))) () = 0 :=
  square_jet tilt_mem u zero

private theorem sign_reversal :
    ∃ u : UnitNode Ambient, tilt u.val = 0 ∧ u.val 2 = 1/4 ∧
      H₄ u.val + H₆ u.val = 3977/32768 ∧
      (1/2:ℝ)^4 * H₄ u.val + (1/2:ℝ)^6 * H₆ u.val = -28999/2097152 := by
  let p : Ambient := WithLp.toLp 2 ![3/4, Real.sqrt 6/4, 1/4]
  have hp : ‖p‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    norm_num [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, p, Matrix.cons_val_two,
      div_pow, Real.sq_sqrt]
  let u : UnitNode Ambient := ⟨p, hp⟩
  refine ⟨u, ?_, rfl, ?_⟩
  · norm_num [tilt, coord, u, p, Matrix.cons_val_two]
  · norm_num [H₄, H₆, P₄, P₆, R, u, p, Matrix.cons_val_two, div_pow, Real.sq_sqrt]

/-- The cubic certificate's sum is positive but its radial extension at half radius
is negative at a genuine singular zero of the tilted quartic. -/
theorem repeated_counterexample :
    ∃ u : UnitNode Ambient,
      firstJet (fun _ : Unit => u) 4 (restrict (mul_mem xy_mem (tilt_pow_mem 2))) () = 0 ∧
      H₄ u.val + H₆ u.val = 3977/32768 ∧
      (1/2:ℝ)^4 * H₄ u.val + (1/2:ℝ)^6 * H₆ u.val = -28999/2097152 := by
  obtain ⟨u, zero, _, values⟩ := sign_reversal
  exact ⟨u, repeated_jet u zero, values⟩

/-- On the tilted circle even the outer sum changes sign. -/
theorem tilted_negative :
    ∃ u : UnitNode Ambient, tilt u.val = 0 ∧ H₄ u.val + H₆ u.val = -347/3125 := by
  let p : Ambient := WithLp.toLp 2 ![3 * Real.sqrt 2/5, Real.sqrt 5/5, Real.sqrt 2/5]
  have hp : ‖p‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    norm_num [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, p, Matrix.cons_val_two,
      div_pow, mul_pow, Real.sq_sqrt]
  refine ⟨⟨p, hp⟩, ?_, ?_⟩
  · norm_num [tilt, coord, p, Matrix.cons_val_two]
    ring
  · have even (n : ℕ) : Real.sqrt 2 ^ (2*n) = (2:ℝ)^n := by
      rw [pow_mul, Real.sq_sqrt (by norm_num)]
    have fourth : Real.sqrt 2 ^ 4 = (2:ℝ)^2 := even 2
    have sixth : Real.sqrt 2 ^ 6 = (2:ℝ)^3 := even 3
    norm_num [H₄, H₆, P₄, P₆, R, p, Matrix.cons_val_two, div_pow, mul_pow, fourth,
      sixth, Real.sq_sqrt]

def latitude : Ambient → ℝ := coord 2 - fun _ => 1/4

theorem latitude_mem : latitude ∈ space Ambient 1 :=
  Submodule.sub_mem _ (coord_mem 2) (const_mem _)

/-- Squaring the latitude factor preserves the entire outer bound while
creating a singular zero where the radial test is negative. -/
theorem repeated_latitude_counterexample :
    (∀ u : UnitNode Ambient, (xy * latitude ^ 2) u.val = 0 → 1/32 ≤ H₄ u.val + H₆ u.val) ∧
    ∃ u : UnitNode Ambient,
      firstJet (fun _ : Unit => u) 4 (restrict (mul_mem xy_mem (pow_mem latitude_mem 2))) () = 0 ∧
      (1/2:ℝ)^4 * H₄ u.val + (1/2:ℝ)^6 * H₆ u.val = -28999/2097152 := by
  constructor
  · intro u zero
    apply even_outer (c := 1/4) (by norm_num)
    change xy u.val * latitude u.val ^ 2 = 0 at zero
    exact mul_eq_zero.mpr ((mul_eq_zero.mp zero).imp_right sq_eq_zero_iff.mp)
  · obtain ⟨u, _, height, _, value⟩ := sign_reversal
    exact ⟨u, square_jet latitude_mem u (sub_eq_zero.mpr height), value⟩

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Meridian
