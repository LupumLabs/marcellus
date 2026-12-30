import Max.Hypotheses.PolyMax.Basic
import Max.Hypotheses.PolyMax.Circles.Kernel

/-! # Opposite pairs on the source circle and the perpendicular testing plane -/

namespace Max.Hypotheses.PolyMax.Circles

open Electrostatics

set_option autoImplicit false
noncomputable section

variable {ι : Type*} {u : ι → ℝ} {x : Space} {t : ℝ}

/-- Only the first and third coordinates enter the test. -/
def scale (x : Space) : ℝ := 1 + x 0 ^ 2 + x 2 ^ 2

def parameter (x : Space) : ℝ := 2 * x 0 / scale x

def fiber (t : ℝ) : Set Space := {x | x 1 = 0 ∧ parameter x = t}

theorem scale_pos (x : Space) : 0 < scale x := by
  unfold scale
  positivity

theorem parameter_mem (x : Space) : parameter x ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [Set.mem_Icc, parameter, le_div_iff₀ (scale_pos x), div_le_iff₀ (scale_pos x)]
  unfold scale
  constructor <;> nlinarith [sq_nonneg (x 0 - 1), sq_nonneg (x 0 + 1), sq_nonneg (x 2)]

theorem mem_fiber_zero : x ∈ fiber 0 ↔ x 1 = 0 ∧ x 0 = 0 := by
  simp [fiber, parameter, (scale_pos x).ne']

/-- The endpoint circles have radius zero. -/
theorem mem_fiber (ht : t ≠ 0) :
    x ∈ fiber t ↔ x 1 = 0 ∧ (x 0 - 1 / t) ^ 2 + x 2 ^ 2 = (1 / t) ^ 2 - 1 := by
  refine and_congr_right fun _ => ?_
  rw [parameter, div_eq_iff (scale_pos x).ne']
  unfold scale
  field_simp
  rw [← mul_right_inj' ht]
  constructor <;> intro h <;> linear_combination -h

theorem fiber_endpoint {x : Space} (ht : t ^ 2 = 1) :
    x ∈ fiber t ↔ x = !₂[t, 0, 0] := by
  have nz : t ≠ 0 := by intro e; simp [e] at ht
  rw [mem_fiber nz, (show 1 / t = t from (div_eq_iff nz).mpr (by nlinarith)), ht, sub_self]
  constructor
  · rintro ⟨h, e⟩
    have a : x 0 = t := sub_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (x 2)]))
    have b : x 2 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (x 0 - t)])
    ext i
    fin_cases i <;> simp [a, h, b]
  · rintro rfl
    simp

theorem fiber_nonempty (ht : t ∈ Set.Icc (-1 : ℝ) 1) : (fiber t).Nonempty := by
  by_cases hz : t = 0
  · exact ⟨0, by rw [hz, mem_fiber_zero]; simp⟩
  have pos : 0 ≤ (1 / t) ^ 2 - 1 := by
    rw [sub_nonneg, div_pow, one_pow, le_div_iff₀ (sq_pos_of_ne_zero hz), one_mul]
    nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr ht.1)]
  exact ⟨!₂[1 / t, 0, Real.sqrt ((1 / t) ^ 2 - 1)], by
    rw [mem_fiber hz]
    simp at pos
    simp [Real.sq_sqrt (sub_nonneg.mpr pos)]⟩

theorem fiber_disjoint {r : ℝ} (h : r ≠ t) : Disjoint (fiber r) (fiber t) :=
  Set.disjoint_left.mpr fun _ hr ht => h (hr.2.symm.trans ht.2)

def height (v : ℝ) : ℝ := Real.sqrt (1 - v ^ 2)

def site (u : ι → ℝ) (j : ι × Bool) : Space :=
  !₂[u j.1, if j.2 then height (u j.1) else -height (u j.1), 0]

def charge (c : ι → ℝ) (j : ι × Bool) : ℝ := if j.2 then c j.1 else -c j.1

private theorem height_sq_pos {v : ℝ} (h : v ∈ Set.Ioo (-1 : ℝ) 1) : 0 < 1 - v ^ 2 := by
  rw [sq]
  exact base_pos h (Set.Ioo_subset_Icc_self h)

theorem height_pos {v : ℝ} (h : v ∈ Set.Ioo (-1 : ℝ) 1) : 0 < height v :=
  Real.sqrt_pos_of_pos (height_sq_pos h)

theorem height_sq {v : ℝ} (h : v ∈ Set.Ioo (-1 : ℝ) 1) : height v ^ 2 = 1 - v ^ 2 :=
  Real.sq_sqrt (height_sq_pos h).le

theorem site_circle (hu : ∀ i, u i ∈ Set.Ioo (-1 : ℝ) 1) (j : ι × Bool) :
    ‖site u j‖ = 1 ∧ site u j 2 = 0 := by
  refine ⟨?_, rfl⟩
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  rcases j with ⟨i, _ | _⟩ <;> simp [site, height_sq (hu i)]

theorem site_injective (hu : ∀ i, u i ∈ Set.Ioo (-1 : ℝ) 1) (inj : Function.Injective u) :
    Function.Injective (site u) := by
  rintro ⟨i, b⟩ ⟨j, d⟩ eq
  have h := congrArg (fun p : Space => p 0) eq
  obtain rfl : i = j := inj h
  have e := congrArg (fun p : Space => p 1) eq
  cases b <;> cases d <;> simp [site] at * <;> linarith [height_pos (hu i)]

theorem off_sites (hu : ∀ i, u i ∈ Set.Ioo (-1 : ℝ) 1)
    (hx : x 1 = 0) (j : ι × Bool) : x ≠ site u j := by
  rintro rfl
  rcases j with ⟨i, _ | _⟩ <;> simp [site, (height_pos (hu i)).ne'] at hx

theorem charge_ne_zero {c : ι → ℝ} (hc : ∀ i, c i ≠ 0) (j : ι × Bool) : charge c j ≠ 0 := by
  unfold charge
  split <;> simp [hc]

theorem dist_sq (hu : ∀ i, u i ∈ Set.Ioo (-1 : ℝ) 1) (hx : x 1 = 0) (j : ι × Bool) :
    dist x (site u j) ^ 2 = scale x * (1 - u j.1 * parameter x) := by
  rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, parameter, mul_sub,
    mul_one, mul_left_comm (scale x), mul_div_cancel₀ _ (scale_pos x).ne']
  rcases j with ⟨i, _ | _⟩ <;> simp [site, hx, height_sq (hu i), scale] <;> ring

end
end Max.Hypotheses.PolyMax.Circles
