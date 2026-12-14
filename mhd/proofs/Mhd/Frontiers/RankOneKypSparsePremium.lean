import Mhd.Frontiers.RankOneKypSparseChart
import Mathlib.Tactic.LinearCombination

/-! Exact pure-pencil minimum in the reduced sparse tangent problem.
The two completion blocks are symmetric and each has three real coordinates.
The argument constructs a polar factor, including the singular cases. -/

namespace Mhd.RankOneKypSparsePremium

open Matrix RankOneKypSparseChart

noncomputable section

abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℝ

/-- Scalar invariant of the upper-right block alone. -/
def nuclear (C : Mat2) : ℝ := Real.sqrt (trace (C * Cᵀ) + 2 * |C.det|)

/-- Attainable traces with off-block entries fixed to −e C, ordered (0,3 | 1,2). -/
def completionCosts (C : Mat2) (e : ℝ) : Set ℝ :=
  {z | ∃ i j k l m n : ℝ, i + k + l + n = z ∧
    ∀ x y u v : ℝ, 0 ≤
      i*x^2 + 2*j*x*y + k*y^2 + l*u^2 + 2*m*u*v + n*v^2 -
      2*e*(x*(C 0 0*u + C 0 1*v) + y*(C 1 0*u + C 1 1*v))}

theorem nuclear_entries (C : Mat2) :
    nuclear C = Real.sqrt (C 0 0 ^ 2 + C 0 1 ^ 2 + C 1 0 ^ 2 + C 1 1 ^ 2 +
      2 * |C 0 0 * C 1 1 - C 0 1 * C 1 0|) := by
  simp only [nuclear, trace_fin_two, mul_apply, transpose_apply, Fin.sum_univ_two, det_fin_two]
  congr 1
  ring

/-- Evaluation before taking the congruence, for any pair of block factors. -/
theorem nuclear_congruence (A B K : Mat2) :
    nuclear (Aᵀ * K * B) =
      Real.sqrt (trace ((A * Aᵀ) * K * (B * Bᵀ) * Kᵀ) +
        2 * Real.sqrt ((A * Aᵀ).det * (B * Bᵀ).det) * |K.det|) := by
  have hdet : (A * Aᵀ).det * (B * Bᵀ).det = (A.det * B.det)^2 := by
    rw [det_mul, det_mul, det_transpose, det_transpose]
    ring
  unfold nuclear
  rw [hdet, Real.sqrt_sq_eq_abs, det_mul, det_mul, det_transpose, abs_mul, abs_mul,
    abs_mul, transpose_mul, transpose_mul, transpose_transpose, ← Matrix.mul_assoc Bᵀ Kᵀ A, trace_mul_cycle' _ _ A]
  simp only [Matrix.mul_assoc]
  congr 1
  ring

private theorem polar (a b c d : ℝ) (h : 0 ≤ a*d - b*c) :
    ∃ k l r s t : ℝ, k^2 + l^2 = 1 ∧
      0 ≤ r ∧ 0 ≤ t ∧ 0 ≤ r*t - s^2 ∧
      a = r*k - s*l ∧ b = r*l + s*k ∧ c = s*k - t*l ∧ d = s*l + t*k ∧
      r + t = Real.sqrt ((a+d)^2 + (b-c)^2) := by
  let n := Real.sqrt ((a+d)^2 + (b-c)^2)
  have hn : n^2 = (a+d)^2 + (b-c)^2 := Real.sq_sqrt (by positivity)
  rcases (Real.sqrt_nonneg ((a+d)^2 + (b-c)^2)).eq_or_lt with hz | hnpos
  · change 0 = n at hz
    rw [← hz] at hn
    have ha : a = 0 := by nlinarith [sq_nonneg b, sq_nonneg c, sq_nonneg d]
    have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg c, sq_nonneg d]
    have hc : c = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg d]
    have hd : d = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
    exact ⟨1, 0, 0, 0, 0, by simp [ha, hb, hc, hd]⟩
  change 0 < n at hnpos
  let k := (a+d)/n
  let l := (b-c)/n
  have hk : k*n = a+d := div_mul_cancel₀ _ hnpos.ne'
  have hl : l*n = b-c := div_mul_cancel₀ _ hnpos.ne'
  have ho : k^2 + l^2 = 1 := by
    dsimp only [k, l]
    rw [div_pow, div_pow, ← add_div, ← hn, div_self (pow_ne_zero _ hnpos.ne')]
  have hs : -a*l + b*k = c*k + d*l := by
    linear_combination l * hk - k * hl
  refine ⟨k, l, a*k + b*l, -a*l + b*k, -c*l + d*k, ho, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply nonneg_of_mul_nonneg_left _ hnpos
    rw [add_mul, mul_assoc, mul_assoc, hk, hl]
    nlinarith only [h, sq_nonneg a, sq_nonneg b]
  · apply nonneg_of_mul_nonneg_left _ hnpos
    rw [add_mul, mul_assoc, mul_assoc, hk, hl]
    nlinarith only [h, sq_nonneg c, sq_nonneg d]
  · rw [pow_two]
    nlinarith only [h, congrArg (fun z => (a*d-b*c)*z) ho, congrArg (fun z => (-a*l+b*k)*z) hs]
  · linear_combination -a * ho
  · linear_combination -b * ho
  · rw [hs]
    linear_combination -c * ho
  · rw [hs]
    linear_combination -d * ho
  · change _ = n
    linear_combination n * ho - k * hk - l * hl

private theorem rotated_minimum (C : Mat2) {e k l r s t : ℝ} (he : 0 ≤ e)
    (ho : k^2 + l^2 = 1) (hr : 0 ≤ r) (ht : 0 ≤ t) (hd : 0 ≤ r*t - s^2)
    (ha : C 0 0 = r*k-s*l) (hb : C 0 1 = r*l+s*k)
    (hc : C 1 0 = s*k-t*l) (hf : C 1 1 = s*l+t*k) :
    IsLeast (completionCosts C e) (2*e*(r+t)) := by
  constructor
  · refine ⟨e*r, e*s, e*t, e*(r*k^2-2*s*k*l+t*l^2),
      e*(r*k*l+s*(k^2-l^2)-t*k*l), e*(r*l^2+2*s*k*l+t*k^2), ?_, ?_⟩
    · linear_combination e*(r+t)*ho
    intro x y u v
    rw [ha, hb, hc, hf]
    have h := block_iff.mp ⟨hr, ht, hd⟩ (x-k*u-l*v) (y+l*u-k*v)
    linear_combination e*h
  · rintro z ⟨i, j, p, q, m, n, rfl, h⟩
    have h₁ := h 1 0 k l
    have h₂ := h 0 1 (-l) k
    rw [ha, hb, hc, hf] at h₁ h₂
    linear_combination h₁ + h₂ + (q+n-2*e*(r+t))*ho

private theorem positive_orientation (C : Mat2) {e : ℝ} (he : 0 ≤ e) (h : 0 ≤ C.det) :
    IsLeast (completionCosts C e) (2*e*nuclear C) := by
  rw [det_fin_two] at h
  obtain ⟨k,l,r,s,t,ho,hr,ht,hd,ha,hb,hc,hf,hs⟩ :=
    polar (C 0 0) (C 0 1) (C 1 0) (C 1 1) h
  have hnorm : nuclear C = r+t := by
    rw [nuclear_entries, abs_of_nonneg h, hs]
    congr 1
    ring
  rw [hnorm]
  exact rotated_minimum C he ho hr ht hd ha hb hc hf

/-- The factor two counts both symmetric copies of the block. Two test vectors
give the matching lower bound. No rank or determinant sign hypothesis is needed. -/
theorem completion_minimum (C : Mat2) {e : ℝ} (he : 0 ≤ e) :
    IsLeast (completionCosts C e) (2*e*nuclear C) := by
  rcases le_total 0 C.det with h | h
  · exact positive_orientation C he h
  let F : Mat2 := !![C 0 0, C 0 1; -C 1 0, -C 1 1]
  have hf : F.det = -C.det := by simp [F, det_fin_two]; ring
  have hn : nuclear F = nuclear C := by
    have h₁ : trace (F * Fᵀ) = trace (C * Cᵀ) := by
      simp only [trace_fin_two, mul_apply, Fin.sum_univ_two, transpose_apply]
      simp [F]
    rw [nuclear, nuclear, h₁, hf, abs_neg]
  have hcost : completionCosts F e = completionCosts C e := by
    ext z
    constructor <;> rintro ⟨i,j,k,l,m,n,hz,hp⟩ <;>
      refine ⟨i,-j,k,l,m,n,hz,fun x y u v => ?_⟩ <;>
      have ht := hp x (-y) u v <;> simp [F] at ht ⊢ <;> linear_combination ht
  rw [← hn, ← hcost]
  exact positive_orientation F he (by rw [hf]; exact neg_nonneg.mpr h)

end
end Mhd.RankOneKypSparsePremium
