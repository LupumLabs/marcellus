import Navier.Stokes3Analytic.LongWaveSign.Interval
import Navier.Stokes3Analytic.LongWaveSign.Spectrum

/-! A finite sign gate at a nonzero real wavevector. The entry box must enclose the
actual shifted matrix, including tensor uncertainty and the normalized remainder. -/

namespace Navier.Stokes3Analytic.LongWaveSign

/-- The determinant growth test certifies a negative and a positive real eigenvalue.
An inconclusive result can occur for a box containing growing matrices. -/
inductive GateStatus where
  | decay
  | oppositeSigns
  | inconclusive
  deriving DecidableEq, Repr

namespace EntryBox

/-- Evaluate the two strict tests using rational arithmetic. -/
def classify (B : EntryBox) : GateStatus :=
  if 0 < B.traceLower ∧ 0 < B.detLower then .decay
  else if B.detUpper < 0 then .oppositeSigns
  else .inconclusive

theorem classify_decay_iff (B : EntryBox) :
    B.classify = .decay ↔
      ∀ J, B.Contains J → ∀ z, IsEigenvalue J z → 0 < z.re := by
  have hstatus :
      B.classify = .decay ↔ 0 < B.traceLower ∧ 0 < B.detLower := by
    by_cases h₁ : 0 < B.traceLower ∧ 0 < B.detLower <;>
      by_cases h₂ : B.detUpper < 0 <;> simp [classify, h₁, h₂]
  rw [hstatus]
  constructor
  · rintro ⟨ht, hd⟩ J hJ
    exact (trace_pos_det_pos_iff J).mp ⟨
      (Rat.cast_pos.mpr ht).trans_le (trace_bounds hJ).1,
      (Rat.cast_pos.mpr hd).trans_le (det_bounds hJ).1⟩
  · intro h
    obtain ⟨J, hJ, hj⟩ := B.traceLower_attained
    obtain ⟨K, hK, hk⟩ := B.detLower_attained
    refine ⟨(Rat.cast_pos (K := ℝ)).mp ?_, (Rat.cast_pos (K := ℝ)).mp ?_⟩
    · rw [← hj]
      exact ((trace_pos_det_pos_iff J).mpr (h J hJ)).1
    · rw [← hk]
      exact ((trace_pos_det_pos_iff K).mpr (h K hK)).2

theorem classify_oppositeSigns_iff (B : EntryBox) :
    B.classify = .oppositeSigns ↔
      ∀ J, B.Contains J →
        ∃ r s : ℝ, r < 0 ∧ 0 < s ∧ IsEigenvalue J (r : ℂ) ∧ IsEigenvalue J (s : ℂ) := by
  obtain ⟨J, hJ, hj⟩ := B.detUpper_attained
  have hle : B.detLower ≤ B.detUpper :=
    Rat.cast_le.mp (hj ▸ (det_bounds hJ).1)
  have hstatus : B.classify = .oppositeSigns ↔ B.detUpper < 0 := by
    by_cases hd : B.detUpper < 0
    · have h : ¬ (0 < B.traceLower ∧ 0 < B.detLower) :=
        fun e => (hle.trans hd.le).not_gt e.2
      simp [classify, hd, h]
    · by_cases h : 0 < B.traceLower ∧ 0 < B.detLower <;> simp [classify, hd, h]
  rw [hstatus]
  constructor
  · intro hd K hK
    exact (det_neg_iff_oppositeSigns K).mp ((det_bounds hK).2.trans_lt (Rat.cast_lt_zero.mpr hd))
  · intro h
    exact Rat.cast_lt_zero.mp (hj ▸ (det_neg_iff_oppositeSigns J).mpr (h J hJ))

theorem classify_inconclusive_iff (B : EntryBox) :
    B.classify = .inconclusive ↔
      ¬ (0 < B.traceLower ∧ 0 < B.detLower) ∧ 0 ≤ B.detUpper := by
  rw [← not_lt]
  by_cases h₁ : 0 < B.traceLower ∧ 0 < B.detLower <;>
    by_cases h₂ : B.detUpper < 0 <;> simp [classify, h₁, h₂]

end EntryBox

/-- A decay verdict on the shifted diffusion yields the strict rate for the generator. -/
theorem decayRate_of_classify {B : EntryBox} {D : Matrix (Fin 2) (Fin 2) ℝ} {c τ : ℝ}
    (hτ : τ ≠ 0) (hJ : B.Contains (D - c • (1 : Matrix (Fin 2) (Fin 2) ℝ)))
    (h : B.classify = .decay) :
    ∀ z, IsEigenvalue ((-(τ ^ 2)) • D) z → z.re < -c * τ ^ 2 := by
  intro z hz
  let k : ℝ := -(τ ^ 2)
  have hk : k < 0 := neg_lt_zero.mpr (sq_pos_of_ne_zero hτ)
  let w : ℂ := z / (k : ℂ)
  have hmul : (k : ℂ) * w = z := mul_div_cancel₀ z (Complex.ofReal_ne_zero.mpr hk.ne)
  have hw : IsEigenvalue D w := (isEigenvalue_smul_iff D hk.ne w).mp (by rwa [hmul])
  have hwJ : IsEigenvalue (D - c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) (w - (c : ℂ)) := by
    simpa only [sub_eq_add_neg, neg_smul, Complex.ofReal_neg] using
      (isEigenvalue_add_scalar_iff D (-c) w).mpr hw
  have hcw : c < w.re := by
    simpa only [Complex.sub_re, Complex.ofReal_re, sub_pos] using
      (B.classify_decay_iff.mp h) _ hJ _ hwJ
  have hre : z.re = k * w.re := by
    rw [← hmul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [hre]
  calc
    k * w.re < k * c := mul_lt_mul_of_neg_left hcw hk
    _ = -c * τ ^ 2 := by dsimp [k]; ring

/-- A negative shifted determinant certifies a real generator eigenvalue above the growth rate. -/
theorem growthRate_of_classify {B : EntryBox} {D : Matrix (Fin 2) (Fin 2) ℝ} {d τ : ℝ}
    (hτ : τ ≠ 0) (hJ : B.Contains (D + d • (1 : Matrix (Fin 2) (Fin 2) ℝ)))
    (h : B.classify = .oppositeSigns) :
    ∃ z : ℝ, d * τ ^ 2 < z ∧ IsEigenvalue ((-(τ ^ 2)) • D) (z : ℂ) := by
  obtain ⟨r, _, hr, _, hJr, _⟩ := (B.classify_oppositeSigns_iff.mp h) _ hJ
  let k : ℝ := -(τ ^ 2)
  have hk : k < 0 := neg_lt_zero.mpr (sq_pos_of_ne_zero hτ)
  have hshift : (((r - d : ℝ) : ℂ) + (d : ℂ)) = (r : ℂ) := by
    rw [← Complex.ofReal_add, sub_add_cancel]
  have hrD := (isEigenvalue_add_scalar_iff D d ((r - d : ℝ) : ℂ)).mp
    (by rwa [hshift])
  refine ⟨k * (r - d), ?_, ?_⟩
  · calc
      d * τ ^ 2 = k * (-d) := by dsimp [k]; ring
      _ < k * (r - d) := mul_lt_mul_of_neg_left (by linarith) hk
  · rw [Complex.ofReal_mul]
    exact (isEigenvalue_smul_iff D hk.ne _).mpr hrD

theorem decay_of_classify {B : EntryBox} {D : Matrix (Fin 2) (Fin 2) ℝ} {τ : ℝ}
    (hτ : τ ≠ 0) (hD : B.Contains D) (h : B.classify = .decay) :
    ∀ z, IsEigenvalue ((-(τ ^ 2)) • D) z → z.re < 0 := by
  simpa using decayRate_of_classify (c := 0) hτ (by simpa using hD) h

theorem oppositeSigns_of_classify {B : EntryBox} {D : Matrix (Fin 2) (Fin 2) ℝ} {τ : ℝ}
    (hτ : τ ≠ 0) (hD : B.Contains D) (h : B.classify = .oppositeSigns) :
    ∃ r s : ℝ, r < 0 ∧ 0 < s ∧
      IsEigenvalue ((-(τ ^ 2)) • D) (r : ℂ) ∧ IsEigenvalue ((-(τ ^ 2)) • D) (s : ℂ) := by
  obtain ⟨r, s, hr, hs, hrD, hsD⟩ := (B.classify_oppositeSigns_iff.mp h) _ hD
  let k : ℝ := -(τ ^ 2)
  have hk : k < 0 := neg_lt_zero.mpr (sq_pos_of_ne_zero hτ)
  refine ⟨k * s, k * r, mul_neg_of_neg_of_pos hk hs, mul_pos_of_neg_of_neg hk hr, ?_, ?_⟩
  · rw [Complex.ofReal_mul]
    exact (isEigenvalue_smul_iff D hk.ne _).mpr hsD
  · rw [Complex.ofReal_mul]
    exact (isEigenvalue_smul_iff D hk.ne _).mpr hrD

end Navier.Stokes3Analytic.LongWaveSign
