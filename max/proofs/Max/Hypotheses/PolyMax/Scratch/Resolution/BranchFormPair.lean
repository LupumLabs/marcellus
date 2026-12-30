import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFormGrid

/-! # The two homogeneous derivatives of a binary section

For p(t)=B(t,1) of degree k+1, the restricted partials are p' and
(k+1)p−t p'. Their Sylvester determinant with both degrees fixed at k
is nonzero for a separable section. Padding a degree-deficient second
partial only multiplies by powers of the leading coefficient of p'.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFormPair

open Polynomial

set_option autoImplicit false
noncomputable section

variable {k : ℕ} {p : Polynomial ℝ}

def radial (k : ℕ) (p : Polynomial ℝ) := C ((k:ℝ)+1) * p - X * derivative p

theorem degree (h : p.natDegree = k+1) : (radial k p).natDegree ≤ k := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
  rw [radial,coeff_sub,coeff_C_mul,coeff_X_mul,coeff_derivative]
  by_cases e : j = k
  · rw [e,mul_comm,sub_self]
  rw [coeff_eq_zero_of_natDegree_lt (by omega),mul_zero,zero_mul,sub_zero]

theorem coprime (k : ℕ) (h : p.Separable) : IsCoprime (derivative p) (radial k p) := by
  obtain ⟨u,v,eq⟩ := h
  let z : ℝ := k+1
  have unit : C z⁻¹ * C z = (1:Polynomial ℝ) := by
    rw [← map_mul,inv_mul_cancel₀ (by unfold z; positivity),map_one]
  refine ⟨v+u*C z⁻¹*X,u*C z⁻¹,?_⟩
  change _ + _ * (C z * p - X * derivative p) = _
  calc
    _ = u * (C z⁻¹ * C z) * p + v * derivative p := by ring
    _ = 1 := by rw [unit,mul_one,eq]

theorem first (h : p.natDegree = k+1) : (derivative p).natDegree = k ∧
    (derivative p).coeff k ≠ 0 := by
  refine ⟨by rw [natDegree_derivative,h,Nat.add_sub_cancel],?_⟩
  rw [coeff_derivative,← h,coeff_natDegree]
  have nz : p ≠ 0 := fun e => by rw [e,natDegree_zero] at h; omega
  exact mul_ne_zero (leadingCoeff_ne_zero.mpr nz) (by positivity)

def volume (k : ℕ) (p : Polynomial ℝ) := resultant (derivative p) (radial k p) k k

theorem nonzero (h : p.natDegree = k+1) (sep : p.Separable) : volume k p ≠ 0 := by
  obtain ⟨deg,nz⟩ := first h
  have yes := resultant_ne_zero _ _ (coprime k sep)
  rw [deg] at yes
  have pad := resultant_add_right_deg (derivative p) (radial k p) k
    (radial k p).natDegree (k-(radial k p).natDegree) le_rfl
  rw [Nat.add_sub_of_le (degree h)] at pad
  rw [volume,pad]
  exact mul_ne_zero (pow_ne_zero _ nz) yes

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFormPair
