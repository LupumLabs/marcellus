import Mhd.Kyp.Hall.Locality.HarmonicRate
import Mhd.Kyp.Hall.Locality.ModalTrial
import Mhd.Kyp.Hall.Locality.WaveStorage

/-!
# A finite rate enclosure on every cycle

The moving rotation and the common modal trial agree through the fifth
power of the gap r in the normalized rate. The absolute error after
division by r² is at most r⁴ times the leading constant.
-/

namespace Mhd.Kyp.Hall.Model.Cycle
noncomputable section

open Real Mhd.HallCycle

variable {m : ℕ}

theorem gap_pos (hm : 3 ≤ m) : 0 < sin (π/m) := by
  have mp : (1:ℝ) < m := by exact_mod_cast show 1 < m by omega
  exact sin_pos_of_pos_of_lt_pi (div_pos pi_pos (zero_lt_one.trans mp)) (div_lt_self pi_pos mp)

theorem modal_mem (hm : 3 ≤ m) : jetRate (sin (π/m)) ∈ strictRates m := by
  haveI : NeZero (2*m) := ⟨by omega⟩
  obtain ⟨hl,h⟩ := jet_trial (gap_pos hm)
  exact ⟨hl,inferInstance,homogeneous_of_modes hm h⟩

def cubicCoefficient := 25*Real.sqrt 21/10976

def gapProfile (r : ℝ) := 1/r^2 - 1/8 + 247*r^2/6272 + cubicCoefficient*r^3

theorem weak_rate_lower (hm : 3 ≤ m) {l : ℝ} (hl : l ∈ weakRates m) :
    let r := sin (π/m)
    Real.sqrt (147/32) * (gapProfile r - r^4/16) < l := by
  obtain ⟨hp,inst,c,B,hs,hw⟩ := hl
  obtain ⟨f,hf,he,hd⟩ := dark_wave hm
  have hr := gap_pos hm
  have hb := Harmonic.rate_bound hw hs hp hf hr (sin_le_one _) he (hd c)
  apply lt_of_mul_lt_mul_right _ (sq_nonneg (sin (π/m)))
  rw [mul_assoc]
  convert! hb using 2
  unfold gapProfile cubicCoefficient
  field_simp

theorem cubic_bounds : 0 < cubicCoefficient ∧ cubicCoefficient ≤ 1/80 := by
  unfold cubicCoefficient
  refine ⟨by positivity,?_⟩
  have h : Real.sqrt 21 ≤ 5 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  linarith only [h]

theorem modal_upper {r : ℝ} (hr : 0 < r) (hu : r ≤ 1) :
    jetRate r ≤ Real.sqrt (147/32) * (gapProfile r + r^4) := by
  let b := 247*r^4/6272 + cubicCoefficient*r^5 + r^6
  have hp := cubic_bounds.1
  have hb : 0 ≤ b := by unfold b; positivity
  have h : b ≤ 2*r^4 := by
    unfold b
    linarith only [mul_le_mul_of_nonneg_right cubic_bounds.2 (pow_pos hr 5).le,
      mul_le_of_le_one_right (pow_pos hr 4).le hu,mul_le_of_le_one_right (pow_pos hr 5).le hu,
      pow_pos hr 4]
  rw [jetRate,div_le_iff₀ (by positivity),mul_assoc (Real.sqrt _),
    show (gapProfile r + r^4)*r^2 = 1-r^2/8+b by unfold gapProfile b; field_simp; ring]
  apply Real.sqrt_le_iff.mpr
  refine ⟨mul_nonneg (Real.sqrt_nonneg _) (by linarith only [hb,pow_le_pow_left₀ hr.le hu 2]),?_⟩
  rw [mul_pow,Real.sq_sqrt (by norm_num)]
  have ht := mul_le_mul_of_nonneg_left h (sq_nonneg r)
  have he := sq_nonneg b
  unfold b cubicCoefficient at ht he ⊢
  linarith only [ht,he,pow_pos hr 6]

/-- The same finite error bounds hold for every intermediate rate set.
No attainment or common choice of contrast across sizes is assumed. -/
theorem finite_rate_bounds (hm : 3 ≤ m) {rates : Set ℝ}
    (lo : strictRates m ⊆ rates) (hi : rates ⊆ weakRates m) :
    let r := sin (π/m)
    Real.sqrt (147/32) * (gapProfile r - r^4/16) ≤ sInf rates ∧
    sInf rates ≤ Real.sqrt (147/32) * (gapProfile r + r^4) := by
  have h := lo (modal_mem hm)
  exact ⟨le_csInf ⟨_,h⟩ fun _ hl => (weak_rate_lower hm (hi hl)).le,
    (csInf_le ⟨0,fun _ hl => (hi hl).1.le⟩ h).trans (modal_upper (gap_pos hm) (sin_le_one _))⟩

end
end Mhd.Kyp.Hall.Model.Cycle
