import Mathlib.Data.Nat.Choose.Central
import Navier.HangingFaceFlux.RepairContract.PhysicalRTk.Legendre

/-! The terminal tangential row for q=(1+y)/2, using the exact shifted Legendre polynomials
on each intact affine cell. The local vertical coordinate is y=y₀+h t. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.SelectedBand.CoordinateEdge

noncomputable section

open Polynomial PhysicalRTk

/-- The physical cutoff restricted to one local y-coordinate. -/
def window (y₀ h : ℚ) : ℚ[X] := C ((1+y₀)/2) + C (h/2)*X

/-- Signed unnormalized coefficient of L_(n+1) in q L_n for L_n(t)=P_n(1-2t). -/
def edge (h : ℚ) (n : ℕ) : ℚ := -h*((n : ℚ)+1)/(4*(2*n+1))

/-- The registered basis P_n(2t-1) uses the reversed local parameter. Its affine window
has height -h and its signed edge coefficient is therefore the opposite one. -/
theorem reflected_window (y₀ h : ℚ) :
    (window y₀ h).comp (1-X) = window (y₀+h) (-h) := by
  have h0 : (1+(y₀+h))/2 = (1+y₀)/2 + h/2 := by ring
  have h1 : -h/2 = -(h/2) := by ring
  simp only [window, add_comp, mul_comp, C_comp, X_comp, h0, h1, map_add, map_neg]
  ring

theorem reflected_edge (h : ℚ) (n : ℕ) : edge (-h) n = -edge h n := by
  unfold edge
  ring

private theorem top_coeff (h : ℚ) (n : ℕ) :
    (h/2)*(legendre n).coeff n = edge h n * (legendre (n+1)).coeff (n+1) := by
  have hc : ((n : ℚ)+1) * (Nat.centralBinom (n+1) : ℚ) =
      2*(2*n+1)*(Nat.centralBinom n : ℚ) := by exact_mod_cast Nat.succ_mul_centralBinom_succ n
  have hchoose (j : ℕ) : (j+j).choose j = j.centralBinom := by rw [Nat.centralBinom, two_mul]
  simp only [coeff_legendre_self, hchoose, pow_succ, edge]
  field_simp
  linear_combination -2*h * hc

/-- Subtracting the stated single terminal mode removes all degree above n. Since L_(n+1)
is orthogonal to every polynomial of degree at most n, this identifies the discarded
component for the exact L² projection. -/
theorem remainder_degree (y₀ h : ℚ) (n : ℕ) :
    (window y₀ h * legendre n - C (edge h n)*legendre (n+1)).natDegree ≤ n := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have h0 : (legendre n).coeff (i+1) = 0 := coeff_eq_zero_of_natDegree_lt (by simpa only [natDegree_legendre] using hj)
  simp only [window, add_mul, mul_assoc, coeff_sub, coeff_add, coeff_C_mul, coeff_X_mul, h0, mul_zero, zero_add]
  by_cases hi : i = n
  · subst i
    exact sub_eq_zero.mpr (top_coeff h n)
  · have h1 : (legendre n).coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by rw [natDegree_legendre]; omega)
    have h2 : (legendre (n+1)).coeff (i+1) = 0 := coeff_eq_zero_of_natDegree_lt (by rw [natDegree_legendre]; omega)
    simp [h1, h2]

/-- Squared coefficient after normalizing both shifted Legendre modes in the physical norm. -/
def weight (h : ℝ) (n : ℕ) : ℝ := h^2*((n : ℝ)+1)^2/(16*(2*n+1)*(2*n+3))

/-- Exact uniform coefficient for physical cell heights up to one and caps n≥320. -/
theorem weight_le_320 {h : ℝ} (hh : h ∈ Set.Icc 0 1) {n : ℕ} (hn : 320 ≤ n) :
    weight h n ≤ 103041/6594608 := by
  have hh2 : h^2 ≤ 1 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hh.2) (add_nonneg hh.1 zero_le_one)]
  have hn' : (320 : ℝ) ≤ n := by exact_mod_cast hn
  have hs : (321 : ℝ)^2 ≤ ((n : ℝ)+1)^2 := by gcongr; linarith
  unfold weight
  rw [div_le_iff₀ (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_right hh2 (sq_nonneg ((n : ℝ)+1)), hs]

theorem weighted_constant_strict : (103041/6594608 : ℝ) < (125001/1000000)^2 := by norm_num

end

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.SelectedBand.CoordinateEdge
