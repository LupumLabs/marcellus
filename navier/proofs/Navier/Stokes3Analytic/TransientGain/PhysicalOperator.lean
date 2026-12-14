import Navier.Stokes3Analytic.TransientGain.Equilibrium.Model
import Navier.Stokes3Analytic.TransientGain.PhysicalConvolution

/-! The projected Navier–Stokes linearization about the selected steady solution,
as a map from the entire strong domain into the physical positive fibre. -/

set_option autoImplicit false

namespace Navier.Stokes3Analytic.TransientGain

noncomputable section

theorem primitiveMode_add {l m : Mode} (hl : PrimitiveMode l) (hm : PrimitiveMode m) :
    PrimitiveMode (l + m) := by
  simp only [PrimitiveMode, Pi.add_apply] at hl hm ⊢
  omega

theorem shiftedFrequency_split (l m : Mode) (j : Fin 3) :
    shiftedFrequency l j = kappa equilibriumLengths (l - m) j + shiftedFrequency m j := by
  rw [kappa_eq_ordinaryNormal]
  fin_cases j <;>
    simp [shiftedFrequency, shiftedNormal, ordinaryNormal, Pi.sub_apply, Int.cast_sub] <;> ring

theorem shiftedDot_split (l m : Mode) (v : VelocityRow) :
    shiftedDot l v = Bilinear.dot equilibriumLengths (l - m) v + shiftedDot m v := by
  simp only [shiftedDot_apply, Bilinear.dot]
  conv_lhs => rw [show (∑ j, (shiftedFrequency l j : ℂ) * v j) =
      ∑ j, (((kappa equilibriumLengths (l - m) j : ℝ) : ℂ) + ↑(shiftedFrequency m j)) * v j by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [shiftedFrequency_split l m j, Complex.ofReal_add]]
  simp only [add_mul, Finset.sum_add_distrib]

/-- The coefficient summand for `(z ⋅ ∇_b) w`; the differentiated input is in the shifted fibre. -/
def positiveAdvectionTerm (z w : Coeff) (l m : Mode) : VelocityRow :=
  Complex.I • (shiftedDot m (z (l - m)) • w m)

/-- The coefficient summand for `(w ⋅ ∇) z`; the differentiated input is the ordinary base. -/
def baseAdvectionTerm (z w : Coeff) (l m : Mode) : VelocityRow :=
  Complex.I • (Bilinear.dot equilibriumLengths (l - m) (w m) • z (l - m))

def positiveAdvection (z w : Coeff) : Coeff := fun l => ∑' m, positiveAdvectionTerm z w l m

def baseAdvection (z w : Coeff) : Coeff := fun l => ∑' m, baseAdvectionTerm z w l m

private theorem norm_positiveAdvectionTerm_le (z w : Coeff) (l m : Mode) :
    ‖positiveAdvectionTerm z w l m‖ ≤ ‖z (l - m)‖ * (‖shiftedNormalC m‖ * ‖w m‖) := by
  rw [positiveAdvectionTerm, norm_smul, norm_smul, Complex.norm_I, one_mul]
  calc
    _ ≤ (‖shiftedNormalC m‖ * ‖z (l - m)‖) * ‖w m‖ := mul_le_mul_of_nonneg_right
      (norm_inner_le_norm (𝕜 := ℂ) (shiftedNormalC m) (z (l - m))) (norm_nonneg (w m))
    _ = _ := by ring

private theorem norm_baseAdvectionTerm_le (z w : Coeff) (l m : Mode) :
    ‖baseAdvectionTerm z w l m‖ ≤ ‖w m‖ * (‖kappa equilibriumLengths (l - m)‖ * ‖z (l - m)‖) := by
  rw [baseAdvectionTerm, norm_smul, norm_smul, Complex.norm_I, one_mul]
  calc
    _ ≤ (‖kappa equilibriumLengths (l - m)‖ * ‖w m‖) * ‖z (l - m)‖ := mul_le_mul_of_nonneg_right
      (Bilinear.norm_dot_le equilibriumLengths (l - m) (w m)) (norm_nonneg (z (l - m)))
    _ = _ := by ring

private theorem SelectedEquilibrium.norm_summable (z : SelectedEquilibrium) :
    Summable fun l => ‖z.coefficients l‖ := by
  simpa [InX, weight] using z.inX

private theorem SelectedEquilibrium.gradient_squares_summable (z : SelectedEquilibrium) :
    Summable fun l => (‖kappa equilibriumLengths l‖ * ‖z.coefficients l‖) ^ 2 := by
  let A := ∑' l, ‖z.coefficients l‖
  have hA : ∀ l, ‖z.coefficients l‖ ≤ A := fun l =>
    z.norm_summable.le_tsum l (fun _ _ => norm_nonneg _)
  refine (z.h2.add (z.norm_summable.mul_left A)).of_nonneg_of_le (fun _ => sq_nonneg _) fun l => ?_
  rw [mul_pow]
  have hn := norm_nonneg (z.coefficients l)
  have hk : ‖kappa equilibriumLengths l‖ ^ 2 ≤ ‖kappa equilibriumLengths l‖ ^ 4 + 1 := by
    nlinarith [sq_nonneg (‖kappa equilibriumLengths l‖ ^ 2 - 1)]
  calc
    _ ≤ (‖kappa equilibriumLengths l‖ ^ 4 + 1) * ‖z.coefficients l‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hk (sq_nonneg _)
    _ ≤ _ := by
      rw [add_mul, one_mul, sq ‖z.coefficients l‖]
      exact add_le_add_right (mul_le_mul_of_nonneg_right (hA l) hn) _

private theorem positiveAdvection_memℓp (z : SelectedEquilibrium) (w : positiveStrongDomain) :
    (∀ l, Summable fun m => ‖positiveAdvectionTerm z.coefficients (w : PositiveFibre).val l m‖) ∧
      Memℓp (positiveAdvection z.coefficients (w : PositiveFibre).val) 2 := by
  let g (p l : Mode) := positiveAdvectionTerm z.coefficients (w : PositiveFibre).val l (l - p)
  have hg := fourier_convolution_memℓp (g := g) z.norm_summable (fun _ => norm_nonneg _)
    (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)) (positive_h1 w) (fun p l => by
      simpa [g, sub_sub_cancel] using
        norm_positiveAdvectionTerm_le z.coefficients (w : PositiveFibre).val l (l - p))
  refine ⟨fun l => ?_, ?_⟩
  · exact (Equiv.subLeft l).summable_iff.mp (hg.1 l)
  · rw [show positiveAdvection z.coefficients (w : PositiveFibre).val =
        fun l => ∑' p, g p l from funext fun l =>
          ((Equiv.subLeft l).tsum_eq fun m => positiveAdvectionTerm z.coefficients
            (w : PositiveFibre).val l m).symm]
    exact hg.2

private theorem baseAdvection_memℓp (z : SelectedEquilibrium) (w : positiveStrongDomain) :
    (∀ l, Summable fun m => ‖baseAdvectionTerm z.coefficients (w : PositiveFibre).val l m‖) ∧
      Memℓp (baseAdvection z.coefficients (w : PositiveFibre).val) 2 :=
  fourier_convolution_memℓp (g := fun m l => baseAdvectionTerm z.coefficients
    (w : PositiveFibre).val l m) (positive_h2_summable w) (fun _ => norm_nonneg _)
    (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)) z.gradient_squares_summable
    (fun m l => norm_baseAdvectionTerm_le z.coefficients (w : PositiveFibre).val l m)

/-- The unprojected differential action. The viscosity is `1/20` in physical units. -/
def positiveDifferentialAction (z : SelectedEquilibrium) (w : FourierL2) : Coeff :=
  (1 / 20 : ℂ) • shiftedLaplacian w -
    (positiveAdvection z.coefficients w + baseAdvection z.coefficients w)

private theorem positiveDifferentialAction_memℓp (z : SelectedEquilibrium) (w : positiveStrongDomain) :
    Memℓp (positiveDifferentialAction z (w : PositiveFibre).val) 2 :=
  ((show Memℓp (shiftedLaplacian (w : PositiveFibre).val) 2 from w.property).const_smul _).sub
    ((positiveAdvection_memℓp z w).2.add (baseAdvection_memℓp z w).2)

/-- The output Fourier row of the physical linearized operator. -/
def positiveGeneratorRow (z : SelectedEquilibrium) (w : FourierL2) (l : Mode) : VelocityRow :=
  positiveProject l (positiveDifferentialAction z w l)

theorem positiveGeneratorRow_eq (z : SelectedEquilibrium) (w : PositiveFibre) (l : Mode) :
    positiveGeneratorRow z w.val l =
      -((shiftedNormSq l / 20 : ℝ) : ℂ) • w.val l - positiveProject l
        (positiveAdvection z.coefficients w.val l + baseAdvection z.coefficients w.val l) := by
  have hw : shiftedDot l (w.val l) = 0 := by
    rw [shiftedDot_apply]
    exact w.property.2 l
  simp only [positiveGeneratorRow, positiveDifferentialAction, Pi.sub_apply, Pi.smul_apply,
    Pi.add_apply, shiftedLaplacian_apply, map_sub, map_smul, positiveProject_eq_self l hw,
    smul_smul, Complex.ofReal_div, Complex.ofReal_ofNat]
  rw [show (1 / 20 : ℂ) * -(shiftedNormSq l : ℂ) = -((shiftedNormSq l : ℂ) / 20) by ring]

private theorem positiveGeneratorRow_memℓp (z : SelectedEquilibrium) (w : positiveStrongDomain) :
    Memℓp (positiveGeneratorRow z (w : PositiveFibre).val) 2 := by
  refine memℓp_two_of_summable_sq <|
    (summable_sq_of_memℓp_two (positiveDifferentialAction_memℓp z w)).of_nonneg_of_le
      (fun _ => sq_nonneg _) fun l => ?_
  exact pow_le_pow_left₀ (norm_nonneg _) (positiveProject_norm_le l _) _

private theorem positiveGeneratorRow_fibre (z : SelectedEquilibrium) (w : PositiveFibre)
    (q : FourierL2) (hq : ∀ l, q l = positiveGeneratorRow z w.val l) : InPositiveFibre q := by
  constructor
  · intro l hl
    have hu (m : Mode) : z.coefficients (l - m) = 0 ∨ w.val m = 0 := by
      by_cases hm : PrimitiveMode m
      · left
        apply z.primitive
        intro hp
        exact hl (by simpa only [sub_add_cancel, PrimitiveMode] using primitiveMode_add hp hm)
      · exact Or.inr (w.property.1 m hm)
    have ha : positiveAdvection z.coefficients w.val l = 0 := by
      unfold positiveAdvection
      simp only [show (fun m => positiveAdvectionTerm z.coefficients w.val l m) = 0 from
        funext fun m => by
          rcases hu m with hb | hw
          · simp [positiveAdvectionTerm, hb, shiftedDot]
          · simp [positiveAdvectionTerm, hw]]
      simp
    have hb : baseAdvection z.coefficients w.val l = 0 := by
      unfold baseAdvection
      simp only [show (fun m => baseAdvectionTerm z.coefficients w.val l m) = 0 from
        funext fun m => by
          rcases hu m with hb | hw
          · simp [baseAdvectionTerm, hb]
          · simp [baseAdvectionTerm, hw, Bilinear.dot]]
      simp
    rw [hq, positiveGeneratorRow_eq, w.property.1 l hl, ha, hb]
    simp
  · intro l
    rw [← shiftedDot_apply, hq]
    exact shiftedDot_positiveProject l _

private theorem positiveGeneratorRow_add (z : SelectedEquilibrium)
    (w v : positiveStrongDomain) (l : Mode) :
    positiveGeneratorRow z ((w + v : positiveStrongDomain) : PositiveFibre).val l =
      positiveGeneratorRow z (w : PositiveFibre).val l + positiveGeneratorRow z (v : PositiveFibre).val l := by
  have h₁ (m : Mode) : positiveAdvectionTerm z.coefficients ((w + v : positiveStrongDomain) : PositiveFibre).val l m =
      positiveAdvectionTerm z.coefficients (w : PositiveFibre).val l m +
      positiveAdvectionTerm z.coefficients (v : PositiveFibre).val l m := by
    simp [positiveAdvectionTerm, smul_add]
  have h₂ (m : Mode) : baseAdvectionTerm z.coefficients ((w + v : positiveStrongDomain) : PositiveFibre).val l m =
      baseAdvectionTerm z.coefficients (w : PositiveFibre).val l m +
      baseAdvectionTerm z.coefficients (v : PositiveFibre).val l m := by
    simp [baseAdvectionTerm, Bilinear.dot, mul_add, Finset.sum_add_distrib, add_smul, smul_add]
  simp only [positiveGeneratorRow, positiveDifferentialAction, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
    positiveAdvection, baseAdvection]
  simp_rw [h₁, h₂]
  rw [((positiveAdvection_memℓp z w).1 l).of_norm.tsum_add ((positiveAdvection_memℓp z v).1 l).of_norm,
    ((baseAdvection_memℓp z w).1 l).of_norm.tsum_add ((baseAdvection_memℓp z v).1 l).of_norm]
  simp only [shiftedLaplacian_apply, lp.coeFn_add, Submodule.coe_add, Pi.add_apply, smul_add, map_add, map_sub]
  abel

private theorem positiveGeneratorRow_smul (z : SelectedEquilibrium) (c : ℂ)
    (w : positiveStrongDomain) (l : Mode) :
    positiveGeneratorRow z ((c • w : positiveStrongDomain) : PositiveFibre).val l =
      c • positiveGeneratorRow z (w : PositiveFibre).val l := by
  have h₁ (m : Mode) : positiveAdvectionTerm z.coefficients ((c • w : positiveStrongDomain) : PositiveFibre).val l m =
      c • positiveAdvectionTerm z.coefficients (w : PositiveFibre).val l m := by
    simp only [positiveAdvectionTerm, Submodule.coe_smul, lp.coeFn_smul, Pi.smul_apply, smul_smul]
    congr 1
    ring
  have h₂ (m : Mode) : baseAdvectionTerm z.coefficients ((c • w : positiveStrongDomain) : PositiveFibre).val l m =
      c • baseAdvectionTerm z.coefficients (w : PositiveFibre).val l m := by
    simp only [baseAdvectionTerm, Submodule.coe_smul, lp.coeFn_smul, Pi.smul_apply,
      Bilinear.dot_eq_inner, inner_smul_right, smul_smul]
    congr 1
    ring
  simp only [positiveGeneratorRow, positiveDifferentialAction, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
    positiveAdvection, baseAdvection]
  simp_rw [h₁, h₂]
  rw [((positiveAdvection_memℓp z w).1 l).of_norm.tsum_const_smul c,
    ((baseAdvection_memℓp z w).1 l).of_norm.tsum_const_smul c]
  simp only [shiftedLaplacian_apply, lp.coeFn_smul, Submodule.coe_smul, Pi.smul_apply, smul_add,
    smul_sub, map_add, map_sub, map_smul, smul_smul]
  congr 2
  ring

/-- The physical generator on every shifted-solenoidal `H²` state. -/
def positiveGenerator (z : SelectedEquilibrium) : positiveStrongDomain →ₗ[ℂ] PositiveFibre where
  toFun w := ⟨⟨positiveGeneratorRow z (w : PositiveFibre).val, positiveGeneratorRow_memℓp z w⟩,
    positiveGeneratorRow_fibre z w _ fun _ => rfl⟩
  map_add' w v := Subtype.ext (lp.ext (funext fun l => positiveGeneratorRow_add z w v l))
  map_smul' c w := Subtype.ext (lp.ext (funext fun l => positiveGeneratorRow_smul z c w l))

theorem positiveGenerator_apply (z : SelectedEquilibrium) (w : positiveStrongDomain) (l : Mode) :
    (positiveGenerator z w).val l = positiveGeneratorRow z (w : PositiveFibre).val l := rfl

end

end Navier.Stokes3Analytic.TransientGain
