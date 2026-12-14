import Mhd.Kyp.Hall.Locality.ModalBlocks
import Mhd.Kyp.Hall.Locality.ModalStorage
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp

/-!
# A common rate for every real homogeneous Hall mode

After multiplication by the squared gap, the trial rate matches the
lower bound through the fifth power. The same polynomial offset works
all the way to frequency one. Increasing the rate while keeping the
scaled offset fixed only decreases the performance penalty.
-/

namespace Mhd.Kyp.Hall.Model.Cycle
noncomputable section

open Matrix

/-- The common rate at singular-value gap `r`. -/
def jetRate (r : ℝ) : ℝ :=
  Real.sqrt (147/32 * (1 - r^2/4 + 37*r^4/392 + 25*Real.sqrt 21*r^5/5488 + r^6)) / r^2

namespace Modal

attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three

private def scale (s : ℝ) := 1 - s^2/4 + 37*s^4/392 + 25*Real.sqrt 21*s^5/5488 + s^6

private theorem scale_lower {s : ℝ} (hs : 0 < s) : 7/8 ≤ scale s := by
  unfold scale
  have h₅ : 0 ≤ Real.sqrt 21*s^5 := by positivity
  rcases le_total s (1/2) with h|h
  · linarith only [pow_le_pow_left₀ hs.le h 2,show 0 ≤ s^4 by positivity,h₅,
      show 0 ≤ s^6 by positivity]
  linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) h 2)
    (show 0 ≤ s^4 by positivity),sq_nonneg (s^2-1/2),h₅,show 0 ≤ s^4 by positivity]

private theorem scale_pos {s : ℝ} (hs : 0 < s) : 0 < scale s :=
  lt_of_lt_of_le (by norm_num) (scale_lower hs)

private theorem budget {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s) (hu : s ≤ 1) :
    147/32 * scale s ≤ (jetRate r * s^2)^2 := by
  have hs := hr.trans_le hrs
  have h : scale s * r^4 ≤ scale r * s^4 := by
    have h₁ : s^4*r^4 ≤ r^2 := by
      have h₀ : s^4 ≤ 1 := by simpa using pow_le_pow_left₀ hs.le hu 4
      exact (mul_le_of_le_one_left (by positivity) h₀).trans
        (pow_le_pow_of_le_one hr.le (hrs.trans hu) (by decide))
    have h₂ : 0 ≤ s^2+r^2-s^2*r^2/4 - s^4*r^4 - s^2/2 := by
      linarith only [h₁,sq_nonneg s,
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le (hrs.trans hu) 2) (sq_nonneg s)]
    have h₃ : 25*Real.sqrt 21*s^4*r^4/5488 ≤ s^3/2 := by
      have h₀ : 25*Real.sqrt 21/5488 ≤ 1/2 := by
        nlinarith only [Real.sq_sqrt (show (0:ℝ) ≤ 21 by norm_num)]
      have h₄ : s^4*r^4 ≤ s^3 := by
        have h₅ : r^4 ≤ 1 := by simpa using pow_le_pow_left₀ hr.le (hrs.trans hu) 4
        exact (mul_le_of_le_one_right (by positivity) h₅).trans
          (pow_le_pow_of_le_one hs.le hu (by decide))
      linarith only [mul_le_mul_of_nonneg_right h₀ (show 0 ≤ s^4*r^4 by positivity),h₄]
    have h₄ : 0 ≤ (s+r)*(s^2+r^2-s^2*r^2/4-s^4*r^4) -
        25*Real.sqrt 21*s^4*r^4/5488 := by
      linarith only [h₃,mul_nonneg (add_nonneg hs.le hr.le) h₂,show 0 ≤ r*s^2 by positivity]
    unfold scale
    linarith only [mul_nonneg (sub_nonneg.mpr hrs) h₄]
  change _ ≤ (Real.sqrt (147/32 * scale r) / r^2 * s^2)^2
  rw [mul_pow,div_pow,Real.sq_sqrt (mul_nonneg (by norm_num) (scale_pos hr).le),
    div_mul_eq_mul_div _ _ ((s^2)^2),le_div_iff₀ (by positivity)]
  linarith only [h]

private def affine (s : ℝ) (x : Fin 4 → ℝ) : ℝ :=
  s^2 * (-(x 0)^2 - (x 1)^2 + 7/5*((x 2)^2 + (x 3)^2)) +
  4 * ((offset s *ᵥ x) ⬝ᵥ modeG s x)

private def penalty (s : ℝ) (x : Fin 4 → ℝ) : ℝ :=
  ((offset s *ᵥ x) 2)^2 + ((offset s *ᵥ x) 3)^2

private theorem scale_eq (s : ℝ) :
    scale s = 1 - 21*(param s)^2/4 + 333*(param s)^4/8 +
      675*(param s)^5/16 + 9261*(param s)^6 := by
  have h₂ := param_sq s
  have h₄ : s^4 = 441*(param s)^4 := by
    rw [show s^4 = (s^2)^2 by ring,h₂]
    ring
  unfold scale
  linarith only [h₂,h₄,param_fifth s,congrArg (· ^ 3) h₂]

/-- Clearing the rate denominator and a fourth power of the frequency
leaves the two blocks with integral coefficients in the rescaled variable. -/
private theorem residual (s : ℝ) (x : Fin 4 → ℝ) :
    scale s * affine s x - 40/49 * s^2 * penalty s x =
      s^2 * 441 * (param s)^4 / 2634240 * blocks s (param s) x := by
  have h₂ := param_sq s
  have h₃ : s^3 = 21*(param s)^2*s := by rw [pow_succ, h₂]
  have h₄ : s^4 = 441*(param s)^4 := by
    rw [show s^4 = (s^2)^2 by ring,h₂]
    ring
  simp [scale_eq,affine,penalty,modeG,offset,mulVec,dotProduct,Fin.sum_univ_four,
    p,w,u,v,blocks,pair,a,b,c,d,e]
  ring_nf
  rw [h₄,h₃,h₂]
  ring

private theorem performance_eq {s l : ℝ} (hs : 0 < s) (hl : 0 < l) (x : Fin 4 → ℝ) :
    s^2 * modePerformance s l (storage s (l*s^2)) x =
      affine s x - (15/4)/(l*s^2)^2 * s^2 * penalty s x := by
  have h : x ⬝ᵥ modeG s x = 0 := by
    simp [modeG,dotProduct,Fin.sum_univ_four]
    ring
  rw [modePerformance,storage_apply,add_dotProduct,smul_dotProduct,smul_dotProduct,h]
  simp only [affine,penalty,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_zero,zero_add]
  field_simp
  ring

theorem trial {s l : ℝ} (hs : 0 < s) (hu : s ≤ 1) (hl : 0 < l)
    (ht : 147/32 * (1 - s^2/4 + 37*s^4/392 + 25*Real.sqrt 21*s^5/5488 + s^6) ≤ (l*s^2)^2) :
    ModeTrial s l (storage s (l*s^2)) := by
  have hT : 0 < l*s^2 := by positivity
  have hs' : 2 ≤ l*s^2 := by
    have h := scale_lower hs
    unfold scale at h
    nlinarith only [ht,hT,h]
  refine ⟨symmetric _ _,bounds hs hu hs',?_⟩
  intro x hx
  have hκ : scale s * ((15/4)/(l*s^2)^2) ≤ 40/49 := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    unfold scale
    linarith only [ht]
  have h₁ := mul_le_mul_of_nonneg_right hκ
    (mul_nonneg (sq_nonneg s) (show 0 ≤ penalty s x by unfold penalty; positivity))
  have h₂ : 0 < scale s * affine s x - 40/49 * s^2 * penalty s x := by
    rw [residual]
    obtain ⟨ht,ht'⟩ := param_bounds hs hu
    exact mul_pos (by positivity) (blocks_pos ht ht' (param_sq s) hx)
  apply pos_of_mul_pos_right _ (sq_nonneg s)
  rw [performance_eq hs hl]
  apply pos_of_mul_pos_right _ (scale_pos hs).le
  linarith only [h₁,h₂]

end Modal

/-- One common rate suffices for every mode in the full frequency interval. -/
theorem jet_trial {r : ℝ} (hr : 0 < r) :
    0 < jetRate r ∧ ∀ s : ℝ, r ≤ s → s ≤ 1 → ∃ U, ModeTrial s (jetRate r) U := by
  have hl : 0 < jetRate r :=
    div_pos (Real.sqrt_pos.2 (mul_pos (by norm_num) (Modal.scale_pos hr))) (sq_pos_of_pos hr)
  refine ⟨hl,?_⟩
  intro s hrs hs
  exact ⟨_,Modal.trial (hr.trans_le hrs) hs hl (Modal.budget hr hrs hs)⟩

end
end Mhd.Kyp.Hall.Model.Cycle
