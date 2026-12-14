import Navier.Stokes3Analytic.TransientGain.PhysicalFibre
import Mathlib.Algebra.Module.ZLattice.Summable

/-! Fourier estimates for the convection terms on the positive `H²` domain. -/

set_option autoImplicit false

namespace Navier.Stokes3Analytic.TransientGain

noncomputable section

abbrev ScalarL2 := lp (fun _ : Mode => ℝ) 2

private theorem two_toReal_pos : 0 < (2 : ENNReal).toReal := by norm_num

theorem memℓp_two_of_summable_sq {f : Coeff} (hf : Summable fun l => ‖f l‖ ^ 2) : Memℓp f 2 := by
  apply memℓp_gen
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hf

theorem summable_sq_of_memℓp_two {f : Coeff} (hf : Memℓp f 2) :
    Summable fun l => ‖f l‖ ^ 2 := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hf.summable two_toReal_pos

private theorem positive_h2 (w : positiveStrongDomain) :
    Summable (fun l => (shiftedNormSq l * ‖(w : PositiveFibre).val l‖) ^ 2) := by
  have hw : Memℓp (shiftedLaplacian (w : PositiveFibre).val) 2 := w.property
  refine (summable_sq_of_memℓp_two hw).congr fun l => ?_
  rw [shiftedLaplacian_apply, norm_smul, norm_neg, Complex.norm_real,
    Real.norm_of_nonneg (by rw [shiftedNormSq_eq_norm]; positivity)]

theorem positive_h1 (w : positiveStrongDomain) :
    Summable (fun l => (‖shiftedNormalC l‖ * ‖(w : PositiveFibre).val l‖) ^ 2) := by
  have hs := (positive_h2 w).add (summable_sq_of_memℓp_two (w : PositiveFibre).val.property)
  refine hs.of_nonneg_of_le (fun _ => sq_nonneg _) fun l => ?_
  rw [shiftedNormSq_eq_norm, mul_pow, mul_pow]
  calc
    _ ≤ ((‖shiftedNormalC l‖ ^ 2) ^ 2 + 1) * ‖(w : PositiveFibre).val l‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (‖shiftedNormalC l‖ ^ 2 - 1)]) (sq_nonneg _)
    _ = _ := by rw [add_mul, one_mul]

private abbrev IntegerLattice := Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 3)))

private def shiftedLatticePoint (l : Mode) : IntegerLattice :=
  ⟨fun j => (shiftedNormal l j : ℝ),
    ((Pi.basisFun ℝ (Fin 3)).mem_span_iff_repr_mem ℤ _).mpr fun j =>
      ⟨shiftedNormal l j, by simp⟩⟩

private theorem shiftedLatticePoint_injective : Function.Injective shiftedLatticePoint := by
  intro l m h
  funext j
  have hr := congrArg (fun p : IntegerLattice => p.val j) h
  change (shiftedNormal l j : ℝ) = (shiftedNormal m j : ℝ) at hr
  have hi : shiftedNormal l j = shiftedNormal m j := by exact_mod_cast hr
  fin_cases j <;> simp [shiftedNormal] at hi ⊢ <;> omega

private theorem norm_shiftedLatticePoint_le (l : Mode) :
    ‖shiftedLatticePoint l‖ ≤ (960 / Real.pi) * ‖shiftedNormalC l‖ := by
  change ‖(shiftedLatticePoint l).val‖ ≤ _
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro j
  have hk : ‖shiftedNormalC l j‖ = (Real.pi / 960) * ‖(shiftedNormal l j : ℝ)‖ := by
    change ‖((Real.pi / 960 * (shiftedNormal l j : ℝ) : ℝ) : ℂ)‖ = _
    rw [Complex.norm_real, norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ Real.pi / 960)]
  have h := PiLp.norm_apply_le (shiftedNormalC l) j
  rw [hk] at h
  change ‖(shiftedNormal l j : ℝ)‖ ≤ _
  rw [div_mul_eq_mul_div, le_div_iff₀ Real.pi_pos]
  linarith

private theorem shiftedLatticePoint_ne_zero (l : Mode) : shiftedLatticePoint l ≠ 0 := by
  intro h
  have hc : (shiftedNormal l 0 : ℝ) = 0 := congrArg (fun p : IntegerLattice => p.val 0) h
  have hc' : shiftedNormal l 0 = 0 := by exact_mod_cast hc
  simp [shiftedNormal] at hc'
  omega

private theorem summable_shifted_inverse_fourth :
    Summable (fun l : Mode => (‖shiftedNormalC l‖⁻¹) ^ 4) := by
  have hr : Module.finrank ℤ IntegerLattice < 4 := by
    rw [ZLattice.rank ℝ, Module.finrank_fintype_fun_eq_card]
    decide
  have hs := (ZLattice.summable_norm_pow_inv IntegerLattice 4 hr).comp_injective
    shiftedLatticePoint_injective
  refine (hs.mul_left ((960 / Real.pi) ^ 4)).of_nonneg_of_le (fun _ => by positivity) fun l => ?_
  have hpos : 0 < ‖shiftedNormalC l‖ := norm_pos_iff.mpr (shiftedNormalC_ne_zero l)
  have hlpos : 0 < ‖shiftedLatticePoint l‖ := norm_pos_iff.mpr (shiftedLatticePoint_ne_zero l)
  have hbound : ‖shiftedNormalC l‖⁻¹ ≤ (960 / Real.pi) * ‖shiftedLatticePoint l‖⁻¹ :=
    (inv_le_iff_one_le_mul₀ hpos).mpr <| by
      calc
        1 = ‖shiftedLatticePoint l‖ / ‖shiftedLatticePoint l‖ := (div_self hlpos.ne').symm
        _ ≤ (960 / Real.pi) * ‖shiftedNormalC l‖ / ‖shiftedLatticePoint l‖ :=
          div_le_div_of_nonneg_right (norm_shiftedLatticePoint_le l) hlpos.le
        _ = _ := by ring
  change _ ≤ (960 / Real.pi) ^ 4 * ‖shiftedLatticePoint l‖⁻¹ ^ 4
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) hbound _

/-- On this three-dimensional fibre, `H²` coefficients are absolutely summable. -/
theorem positive_h2_summable (w : positiveStrongDomain) :
    Summable fun l => ‖(w : PositiveFibre).val l‖ := by
  let a : ScalarL2 := ⟨fun l => shiftedNormSq l * ‖(w : PositiveFibre).val l‖,
    memℓp_gen (by simpa only [ENNReal.toReal_ofNat, Real.rpow_two,
      Real.norm_eq_abs, sq_abs] using positive_h2 w)⟩
  let b : ScalarL2 := ⟨fun l => (‖shiftedNormalC l‖⁻¹) ^ 2,
    memℓp_gen (by simpa only [ENNReal.toReal_ofNat, Real.rpow_two,
      Real.norm_eq_abs, sq_abs, ← pow_mul] using summable_shifted_inverse_fourth)⟩
  have hp : (2 : ℝ).HolderConjugate 2 := Real.HolderConjugate.two_two
  have hs := lp.summable_mul (p := 2) (q := 2) (by simpa using hp) a b
  refine hs.congr fun l => ?_
  have hn : ‖shiftedNormalC l‖ ≠ 0 := norm_ne_zero_iff.mpr (shiftedNormalC_ne_zero l)
  change ‖shiftedNormSq l * ‖(w : PositiveFibre).val l‖‖ * ‖(‖shiftedNormalC l‖⁻¹) ^ 2‖ = _
  rw [shiftedNormSq_eq_norm, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  field_simp

/-- The triangle inequality for an `ℓ¹`-summable family of translates in `ℓ²`.
The coordinate sums converge absolutely, and together they belong to `ℓ²`. -/
theorem fourier_convolution_memℓp {g : Mode → Coeff} {c f : Mode → ℝ}
    (hc : Summable c) (hc0 : ∀ p, 0 ≤ c p) (hf0 : ∀ m, 0 ≤ f m)
    (hf : Summable fun m => f m ^ 2)
    (hg : ∀ p l, ‖g p l‖ ≤ c p * f (l - p)) :
    (∀ l, Summable fun p => ‖g p l‖) ∧ Memℓp (fun l => ∑' p, g p l) 2 := by
  let v : ScalarL2 := ⟨f, memℓp_gen (by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using hf)⟩
  have hv : ∀ m, ‖v m‖ = f m := fun m => Real.norm_of_nonneg (hf0 m)
  have hs (p : Mode) : Summable (fun l => (f (l - p)) ^ 2) :=
    (Equiv.subRight p).summable_iff.mpr hf
  let slices (p : Mode) : FourierL2 := ⟨g p, memℓp_two_of_summable_sq <|
    ((hs p).mul_left (c p ^ 2)).of_nonneg_of_le (fun _ => sq_nonneg _) fun l => by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hg p l) _⟩
  have hnorm (p : Mode) : ‖slices p‖ ≤ c p * ‖v‖ := by
    apply lp.norm_le_of_tsum_le two_toReal_pos (mul_nonneg (hc0 p) (norm_nonneg _))
    have hvsq : ‖v‖ ^ 2 = ∑' l, f l ^ 2 := by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two, hv] using
        lp.norm_rpow_eq_tsum two_toReal_pos v
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, mul_pow, hvsq]
    calc
      (∑' l, ‖slices p l‖ ^ 2) ≤ ∑' l, c p ^ 2 * f (l - p) ^ 2 :=
        Summable.tsum_le_tsum (fun l => by
          rw [← mul_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) (hg p l) _)
          (summable_sq_of_memℓp_two (slices p).property) ((hs p).mul_left _)
      _ = c p ^ 2 * ∑' l, f l ^ 2 := by
        rw [tsum_mul_left]
        congr 1
        exact (Equiv.subRight p).tsum_eq (fun l => f l ^ 2)
  have hall : Summable fun p => ‖slices p‖ :=
    (hc.mul_right ‖v‖).of_nonneg_of_le (fun _ => norm_nonneg _) hnorm
  refine ⟨fun l => hall.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_), ?_⟩
  · exact lp.norm_apply_le_norm (by norm_num : (2 : ENNReal) ≠ 0) (slices p) l
  · have hsums (l : Mode) : ((∑' p, slices p : FourierL2) l) = ∑' p, g p l :=
      (lp.evalCLM ℂ (fun _ : Mode => VelocityRow) 2 l).map_tsum hall.of_norm
    rw [← funext hsums]
    exact (∑' p, slices p).property

end

end Navier.Stokes3Analytic.TransientGain
