import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchQuarticKernel

/-! # Signed moment expansion of the physical field through cubic order

For a sample in an R-box about a point at source distance g, the
remainder costs at most 2²⁰ times the unsigned slope times R⁴/g³.
The unsigned majorization is done only after subtracting the first
three actual Taylor coefficients at every source.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchQuarticField

open Electrostatics Conditioned NormedSpace Finset SplitScale
open BranchFlatField BranchFlatMoment BranchFlatCost BranchFlatKernel BranchQuarticTensor
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {ι : Type} [Fintype ι] {v : ι → Space} {n : ℕ}
variable {x a : Space} {p : Fin n → Space} {q : Fin n → ℝ} {R : ℝ}

/-- The cubic coefficient with its Taylor factor 1/6. -/
def third (p : Fin n → Space) (q : Fin n → ℝ) (x w : Space) :=
  ∑ i, (q i / dist x (p i)^5) • atom (normalize (x-p i)) w

private theorem site (off : x ≠ a) (c R : ℝ) (w : Space) (j : Fin 3) :
    let d := dist x a
    let u := normalize (x-a)
    let r := R/d
    c/d^2 * (InvCube.value (arg u w r) * (u j + r * w j) - u j -
      r * linear u w j - r^2 * quad u w j - r^3 * atom u w j) =
    c / dist (x + R • w) a ^ 3 * (x + R • w - a) j - c/d^3 * (x-a) j -
      R*(c/d^3 * w j - (3*c/d^5 * ⟪x-a,w⟫)*(x-a) j) - R^2 * (c/d^4 * quad u w j) -
      R^3 * (c/d^5 * atom u w j) := by
  intro d u r
  have pos : 0 < d := dist_pos.mpr off
  have unit : ‖u‖ = 1 := norm_normalize (sub_ne_zero.mpr off)
  have eq : d • u = x-a := by unfold d u; rw [dist_eq_norm,norm_smul_normalize]
  have move : x + R • w - a = d • (u + r • w) := by
    rw [smul_add,eq,smul_smul,show d*r = R by unfold r; field_simp]
    abel
  rw [value_eq unit,dist_eq_norm (x + R • w),move,norm_smul,Real.norm_eq_abs,abs_of_pos pos,
    ← eq,real_inner_smul_left,mul_pow,div_mul_eq_div_div]
  simp only [linear,PiLp.smul_apply,PiLp.add_apply,PiLp.sub_apply,smul_eq_mul,r]
  field_simp

private theorem single (box : UnitBox v) (off : x ≠ a) (hR : 0 < R)
    (tiny : 32*R ≤ dist x a) (c : ℝ) (j : Fin 3) :
    Cost v (fun i => c / dist (x + R • v i) a ^ 3 * (x + R • v i - a) j -
      c / dist x a ^ 3 * (x-a) j -
      R * (c / dist x a ^ 3 * v i j - (3*c / dist x a ^ 5 * ⟪x-a,v i⟫)*(x-a) j) -
      R^2 * (c / dist x a ^ 4 * quad (normalize (x-a)) (v i) j) -
      R^3 * (c / dist x a ^ 5 * atom (normalize (x-a)) (v i) j))
      (|c / dist x a ^ 2| * (2^20 * (R / dist x a)^4)) := by
  have hd := dist_pos.mpr off
  have small : 32 * (R/dist x a) ≤ 1 := by
    rwa [← mul_div_assoc,div_le_iff₀ hd,one_mul]
  have h := BranchQuarticKernel.remainder box (norm_normalize (sub_ne_zero.mpr off))
    (by positivity) small j
  exact (h.scale _).congr fun i => site off c R (v i) j

private theorem price {d g : ℝ} (hg : 0 < g) (le : g ≤ d) (hR : 0 < R) (c : ℝ) :
    |c / d ^ 2| * (2^20 * (R / d)^4) ≤ 2^20 * R^4/g^3 * (|c| / d^3) := by
  have hd := hg.trans_le le
  rw [abs_div,abs_of_pos (by positivity : 0 < d^2)]
  calc
    _ = 2^20 * R^4/d^3 * (|c| / d^3) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ hg.le le _)) (by positivity)

theorem expansion [NeZero n] (box : UnitBox v) (off : ∀ i, x ≠ p i) (hR : 0 < R)
    (tiny : 32*R ≤ gap p x) (q : Fin n → ℝ) (j : Fin 3) :
    Cost v (fun i => field p q (x + R • v i) j - field p q x j -
      R * fderiv ℝ (field p q) x (v i) j - R^2 * term p q x (v i) j -
      R^3 * third p q x (v i) j)
      (2^20 * R^4/(gap p x)^3 * slope p q x) := by
  have h := total fun k => (single box (off k) hR (tiny.trans (nearest p x k)) (q k) j).mono
    (price (gap_pos off) (nearest p x k) hR (q k))
  simpa only [field,weight,term,third,fderiv_field off,jacobian_apply,WithLp.ofLp_sum,
    Finset.sum_apply,PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul,mul_sum,mul_sub,Conditioned.slope,
    sum_sub_distrib] using h

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchQuarticField
