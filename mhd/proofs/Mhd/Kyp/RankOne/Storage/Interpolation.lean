import Mhd.Kyp.RankOne.Storage.Hyperplane

/-! Exact interpolation of the sparse storage premium.

Rotate the two columns of the weighted target through a specified angle.
A line in the direction of the rotated target and an entire supporting
hyperplane give the same optimal price. The construction also covers
the full recovery and zero improvement endpoints. -/

namespace Mhd.Kyp.RankOne.Storage

open Matrix RankOneKypCollisionBase RankOneKypStrictTangent RankOneKypSparsePremium
open Set

noncomputable section

/-- Right multiplication by a planar rotation when a² + b² = 1. -/
def rotate (C : Mat2) (a b : ℝ) : Mat2 :=
  !![a * C 0 0 + b * C 0 1, a * C 0 1 - b * C 0 0;
     a * C 1 0 + b * C 1 1, a * C 1 1 - b * C 1 0]

variable {a b : ℝ}

theorem rotate_det (C : Mat2) (h : a^2 + b^2 = 1) : (rotate C a b).det = C.det := by
  simp [rotate, det_fin_two]
  linear_combination (C 0 0 * C 1 1 - C 0 1 * C 1 0) * h

theorem rotate_nuclear (C : Mat2) (h : a^2 + b^2 = 1) :
    nuclear (rotate C a b) = nuclear C := by
  rw [nuclear, nuclear, rotate_det C h]
  congr 2
  simp only [trace_fin_two, mul_apply, Fin.sum_univ_two, transpose_apply]
  simp [rotate]
  linear_combination (C 0 0^2 + C 0 1^2 + C 1 0^2 + C 1 1^2) * h

private theorem nuclear_smul (C : Mat2) (hb : 0 ≤ b) : nuclear (b • C) = b * nuclear C := by
  rw [nuclear, nuclear, ← Real.sqrt_sq hb, ← Real.sqrt_mul (sq_nonneg b)]
  congr 1
  rw [Real.sqrt_sq hb, det_smul, Fintype.card_fin, abs_mul, abs_of_nonneg (sq_nonneg b)]
  simp only [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, trace_smul, smul_eq_mul]
  ring

private theorem decompose (C : Mat2) (h : a^2 + b^2 = 1) :
    C - a • rotate C a b = b • rotate C b (-a) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotate]
  · linear_combination -C 0 0 * h
  · linear_combination -C 0 1 * h
  · linear_combination -C 1 0 * h
  · linear_combination -C 1 1 * h

private theorem orthogonal (C : Mat2) (a b : ℝ) :
    polarPair (orientation (rotate C b (-a))) (rotate C b (-a)) (rotate C a b) = 0 := by
  unfold orientation
  split <;> simp [polarPair, rotate] <;> ring

private theorem support {R D : Mat2} (hr : R.det ≠ 0)
    (hd : polarPair (orientation R) R D = 0) (hb : 0 ≤ b) :
    b * nuclear R ≤ nuclear (b • R - D) := by
  rcases hb.eq_or_lt with hz | hp
  · rw [← hz, zero_mul]
    exact Real.sqrt_nonneg _
  have h := mul_le_mul_of_nonneg_left ((nuclear_flat_iff hr D).mpr hd b⁻¹) hb
  rw [← nuclear_smul (R - b⁻¹ • D) hb, smul_sub, smul_inv_smul₀ hp.ne'] at h
  exact h

variable {r : Root}


private theorem premium_eq (f : Factors r) : premium r = 2 * nuclear (reference f) := by
  have h := zero_section f 0
  rw [nuclear_premium r zero_le_one] at h
  simp only [sectionPrice, one_smul, map_zero, sub_zero, one_mul, add_right_inj] at h
  exact h.symm

/-- One added direction and five added directions can realize the same
prescribed fraction of the original premium. Every intermediate subspace
between the displayed line and hyperplane has that price as well. -/
theorem interpolate (f : Factors r) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    ∃ L H : Submodule ℝ Omitted, Module.finrank ℝ L = 1 ∧
      Module.finrank ℝ H = 5 ∧ L ≤ H ∧
      ∀ S : Submodule ℝ Omitted, L ≤ S → S ≤ H → ∀ m : ℝ, 0 ≤ m →
        IsGLB (enrichedCosts r m S)
          (RankOneKypStrictTangent.price r 0 1 m + b * premium r) := by
  let a := Real.sqrt (1 - b^2)
  have h : a^2 + b^2 = 1 := by
    rw [show a^2 = 1 - b^2 from Real.sq_sqrt (by nlinarith only [hb, hb']),
      sub_add_cancel]
  have h' : b^2 + (-a)^2 = 1 := by rw [neg_sq, add_comm, h]
  let C := reference f
  let D := rotate C a b
  let R := rotate C b (-a)
  have hr : R.det ≠ 0 := by rw [show R.det = C.det from rotate_det C h']; exact reference_det f
  obtain ⟨u, hu⟩ := weighted_surjective f D
  have hn : u ≠ 0 := by
    intro hz
    have hd : D.det ≠ 0 := by rw [show D.det = C.det from rotate_det C h]; exact reference_det f
    rw [hz, map_zero] at hu
    exact hd (by rw [← hu, det_fin_two]; simp)
  let L := Submodule.span ℝ ({u} : Set Omitted)
  let H := perpendicular f R
  have hx : u ∈ H := by
    change polarPair (orientation R) R (weighted f u) = 0
    rw [hu]
    exact orthogonal C a b
  have hl : L ≤ H := Submodule.span_le.mpr (singleton_subset_iff.mpr hx)
  refine ⟨L, H, finrank_span_singleton hn, perpendicular_dimension f hr, hl, ?_⟩
  intro S hL hH m hm
  have ha : a • u ∈ S := S.smul_mem a (hL (Submodule.subset_span (mem_singleton u)))
  have he : C - weighted f (a • u) = b • R := by
    rw [map_smul, hu]
    exact decompose C h
  have hnuc : nuclear R = nuclear C := rotate_nuclear C h'
  have hp : sectionPrice f 1 m (a • u) =
      RankOneKypStrictTangent.price r 0 1 m + b * premium r := by
    rw [sectionPrice, one_smul, he, nuclear_smul _ hb, hnuc, premium_eq f]
    unfold C
    ring
  rw [← hp]
  constructor
  · rw [lower_iff f hm S]
    intro v hv
    have hd : polarPair (orientation R) R (weighted f (v - a • u)) = 0 :=
      hH (S.sub_mem hv ha)
    have hh := support hr hd hb
    rw [← nuclear_smul R hb, ← he, map_sub, sub_sub_sub_cancel_right] at hh
    simp only [sectionPrice, one_smul]
    exact add_le_add_right (mul_le_mul_of_nonneg_left hh (by norm_num)) _
  intro j hj
  exact (lower_iff f hm S _).mp hj (a • u) ha

end
end Mhd.Kyp.RankOne.Storage
