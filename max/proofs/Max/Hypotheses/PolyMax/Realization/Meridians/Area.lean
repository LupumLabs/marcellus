import Max.Hypotheses.PolyMax.Realization.Meridians.Moments

/-! # Spherical means in the complex monomial basis

Rotation kills every mode with unequal transverse exponents. The
remaining modes integrate by the height formula on the sphere.
-/

namespace Max.Hypotheses.PolyMax.Realization.Meridians

open Electrostatics SpherePolynomial RepresentedKernel MeasureTheory Polynomial
open scoped ComplexConjugate RealInnerProductSpace

set_option autoImplicit false
noncomputable section

def phase (z : ℂ) (b c : ℕ) : ℂ := z^b * (conj z)^c

theorem phase_mul (z w : ℂ) (b c : ℕ) :
    phase (z*w) b c = phase z b c * phase w b c := by
  simp only [phase, map_mul, mul_pow]
  ring

theorem phase_pow (z : ℂ) (k b c : ℕ) :
    phase (z^k) b c = (phase z b c)^k := by
  simp only [phase, map_pow, mul_pow, ← pow_mul, Nat.mul_comm k]

theorem phase_diag {z : ℂ} (hz : ‖z‖ = 1) (b : ℕ) : phase z b b = 1 := by
  rw [phase, ← mul_pow, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
  simp

theorem phase_ne {z : ℂ} {L b c : ℕ} (prim : IsPrimitiveRoot z L)
    (hb : b < L) (hc : c < L) (ne : b ≠ c) : phase z b c ≠ 1 := by
  intro eq
  apply ne
  apply prim.pow_inj hb hc
  have diag := phase_diag (prim.norm'_eq_one (by omega)) c
  rw [← eq, phase, phase] at diag
  exact mul_right_cancel₀ (pow_ne_zero c ((_root_.map_ne_zero (conj : ℂ →+* ℂ)).mpr (prim.ne_zero (by omega)))) diag.symm

theorem unit_sum_sq {z : ℂ} (hz : ‖z‖ = 1) : z.re^2 + z.im^2 = 1 := by
  simpa [Complex.normSq_apply, sq] using (Complex.normSq_eq_norm_sq z).trans (by rw [hz, one_pow])

private def rotate (z : ℂ) (hz : ‖z‖ = 1) : Space ≃ₗᵢ[ℝ] Space :=
  let T : Space →ₗᵢ[ℝ] Space :=
    { toFun := fun x => !₂[z.re * x 0 - z.im * x 2, x 1, z.im * x 0 + z.re * x 2]
      map_add' := by
        intro x y
        ext k
        fin_cases k <;> simp <;> ring
      map_smul' := by
        intro r x
        ext k
        fin_cases k <;> simp <;> ring
      norm_map' := by
        intro x
        apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
          Fin.sum_univ_three, Fin.sum_univ_three]
        change (z.re * x 0 - z.im * x 2)^2 + x 1^2 + (z.im * x 0 + z.re * x 2)^2 = _
        linear_combination (x 0^2 + x 2^2) * unit_sum_sq hz }
  T.toLinearIsometryEquiv rfl

private theorem mode_rotate (a b c : ℕ) {z : ℂ} (hz : ‖z‖ = 1) (x : Space) :
    mode a b c (rotate z hz x) = phase z b c * mode a b c x := by
  have e : transverse (rotate z hz x) = z * transverse x := by
    change (↑(z.re * x 0 - z.im * x 2) : ℂ) + ↑(z.im * x 0 + z.re * x 2) * Complex.I = _
    apply Complex.ext <;> simp [transverse]
    ring
  have h : rotate z hz x 1 = x 1 := rfl
  simp only [mode, phase, e, h, map_mul, mul_pow]
  ring

private theorem mean_re {f : Space → ℂ} (hf : Continuous f) :
    (mean f).re = ⨍ x, (f x.val).re ∂σ := by
  rw [mean, average_eq, average_eq, Complex.smul_re]
  exact congrArg ((σ.real Set.univ)⁻¹ • ·) (integral_re (integrable_sphere hf)).symm

private theorem mean_im {f : Space → ℂ} (hf : Continuous f) :
    (mean f).im = ⨍ x, (f x.val).im ∂σ := by
  rw [mean, average_eq, average_eq, Complex.smul_im]
  exact congrArg ((σ.real Set.univ)⁻¹ • ·) (integral_im (integrable_sphere hf)).symm

private theorem invariant {f : Space → ℂ} (hf : Continuous f) (T : Space ≃ₗᵢ[ℝ] Space) :
    mean f = mean (fun x => f (T x)) := by
  apply Complex.ext
  · rw [mean_re hf, mean_re (f := fun x => f (T x)) (hf.comp T.continuous)]
    exact area_invariant T _ (Complex.continuous_re.comp hf)
  · rw [mean_im hf, mean_im (f := fun x => f (T x)) (hf.comp T.continuous)]
    exact area_invariant T _ (Complex.continuous_im.comp hf)

theorem mean_zero {z : ℂ} (hz : ‖z‖ = 1) {b c : ℕ} (ne : phase z b c ≠ 1)
    (a : ℕ) : mean (mode a b c) = 0 := by
  have eq := invariant (continuous_mode a b c) (rotate z hz)
  simp_rw [mode_rotate a b c hz] at eq
  rw [mean_scale] at eq
  exact (mul_eq_zero.mp (show (phase z b c - 1) * mean (mode a b c) = 0 from
    by rw [sub_mul, one_mul, ← eq, sub_self])).resolve_left (sub_ne_zero.mpr ne)

def radial (a j : ℕ) : ℝ[X] := X^a * (1-X^2)^j

theorem radial_degree (a j : ℕ) : (radial a j).natDegree ≤ a + 2*j := by
  have h : (1-X^2 : ℝ[X]).natDegree ≤ 2 := (natDegree_sub_le _ _).trans (by simp)
  have p := natDegree_pow_le.trans (Nat.mul_le_mul_left j h)
  apply natDegree_mul_le.trans
  rw [natDegree_X_pow, Nat.mul_comm 2]
  exact Nat.add_le_add_left p a

def moment (a j : ℕ) : ℝ := (∫ t in (-1 : ℝ)..1, (radial a j).eval t) / 2

theorem mean_diagonal (a b : ℕ) : mean (mode a b b) = ↑(moment a b) := by
  let axis : UnitNode Space := ⟨EuclideanSpace.single 1 1, by simp⟩
  let f (x : Space) := (radial a b).eval ⟪axis.val,x⟫
  have eq (x : sphere) : mode a b b x.val = (f x.val : ℂ) := by
    have hx : ‖x.val‖ = 1 := by simp
    have sqnorm := EuclideanSpace.real_norm_sq_eq x.val
    rw [hx, Fin.sum_univ_three] at sqnorm
    have val : Complex.normSq (transverse x.val) = 1 - (x.val 1)^2 := by
      simp [Complex.normSq_apply, transverse]
      nlinarith
    have ax : ⟪axis.val,x.val⟫ = x.val 1 := by simp [axis, EuclideanSpace.inner_single_left]
    rw [mode, mul_assoc, ← mul_pow, Complex.mul_conj, val]
    simp [f, radial, ax]
  have same : mean (mode a b b) = mean (fun x => (f x : ℂ)) := by
    simp only [mean, eq]
  rw [same, mean_real, moment, Latitude.Circle.height_integral (by simp [Space]) axis]
  unfold f
  push_cast
  ring

end
end Max.Hypotheses.PolyMax.Realization.Meridians
