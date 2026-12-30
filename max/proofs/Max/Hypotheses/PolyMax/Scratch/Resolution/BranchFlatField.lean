import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFlatKernel
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchSpectrum

/-! # Quadratic expansion on arbitrary finite samples of the physical field

Rescale distances separately at every source. The uniform signed-moment
cost of the third-order remainder is at most 65536 times the unsigned
slope times R³/g², where g is the pole distance at the centre. A flat
derivative supplies the first-order estimate in the same norm.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFlatField

open Electrostatics Conditioned NormedSpace Finset SplitScale
open BranchSpectrum BranchFlatMoment BranchFlatCost BranchFlatKernel
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {ι : Type} [Fintype ι] {v : ι → Space} {n L : ℕ}
variable {x a : Space} {p : Fin n → Space} {q : Fin n → ℝ} {R : ℝ}

/-- Quadratic coefficient of the physical field, with the Taylor factor 1/2. -/
def term (p : Fin n → Space) (q : Fin n → ℝ) (x w : Space) :=
  ∑ i, (q i / dist x (p i)^4) • quad (normalize (x-p i)) w

theorem projection (p : Fin n → Space) (q : Fin n → ℝ) (x w y : Space) :
    2 * ⟪y,term p q x w⟫ = BranchMoment.moment p q x w y := by
  rw [term,inner_sum,mul_sum,BranchMoment.moment]
  refine sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_right,quad,inner_sub_right,real_inner_smul_right,
    real_inner_smul_right,BranchMoment.angular]
  ring

private theorem site (off : x ≠ a) (c R : ℝ) (w : Space) (j : Fin 3) :
    let d := dist x a
    let u := normalize (x-a)
    let r := R/d
    c/d^2 * (InvCube.value (arg u w r) * (u j + r * w j) - u j -
      r * linear u w j - r^2 * quad u w j) =
    c / dist (x + R • w) a ^ 3 * (x + R • w - a) j - c/d^3 * (x-a) j -
      R*(c/d^3 * w j - (3*c/d^5 * ⟪x-a,w⟫)*(x-a) j) - R^2 * (c/d^4 * quad u w j) := by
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
      R^2 * (c / dist x a ^ 4 * quad (normalize (x-a)) (v i) j))
      (|c / dist x a ^ 2| * (65536 * (R / dist x a)^3)) := by
  have hd := dist_pos.mpr off
  have small : 32 * (R/dist x a) ≤ 1 := by
    rwa [← mul_div_assoc,div_le_iff₀ hd,one_mul]
  have h := remainder box (norm_normalize (sub_ne_zero.mpr off)) (by positivity) small j
  exact (h.scale _).congr fun i => site off c R (v i) j

private theorem price {d g : ℝ} (hg : 0 < g) (le : g ≤ d) (hR : 0 < R) (c : ℝ) :
    |c / d ^ 2| * (65536 * (R / d)^3) ≤ 65536 * R^3/g^2 * (|c| / d^3) := by
  have hd := hg.trans_le le
  rw [abs_div,abs_of_pos (by positivity : 0 < d^2)]
  calc
    _ = 65536 * R^3/d^2 * (|c| / d^3) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ hg.le le _)) (by positivity)

theorem expansion [NeZero n] (box : UnitBox v) (off : ∀ i, x ≠ p i) (hR : 0 < R)
    (tiny : 32*R ≤ gap p x) (q : Fin n → ℝ) (j : Fin 3) :
    Cost v (fun i => field p q (x + R • v i) j - field p q x j -
      R * fderiv ℝ (field p q) x (v i) j - R^2 * term p q x (v i) j)
      (65536 * R^3/(gap p x)^2 * slope p q x) := by
  have h := total fun k => (single box (off k) hR (tiny.trans (nearest p x k)) (q k) j).mono
    (price (gap_pos off) (nearest p x k) hR (q k))
  simpa only [field,weight,term,fderiv_field off,jacobian_apply,WithLp.ofLp_sum,
    Finset.sum_apply,PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul,mul_sum,mul_sub,Conditioned.slope,
    sum_sub_distrib] using h

theorem operator (v : ι → Space) (A : Space →L[ℝ] Space) (j : Fin 3) :
    Cost v (fun i => A (v i) j) (3*‖A‖) := by
  let e (k : Fin 3) : Space := EuclideanSpace.single k 1
  have eq (w : Space) : ∑ k, w k • e k = w := by
    ext l
    simp [WithLp.ofLp_sum,Finset.sum_apply,e,Pi.single_apply]
  have h (k : Fin 3) : Cost v (fun i => A (e k) j * v i k) ‖A‖ := by
    refine ((coord v k).scale _).mono ?_
    rw [mul_one,← Real.norm_eq_abs]
    refine (PiLp.norm_apply_le _ _).trans ((A.le_opNorm _).trans ?_)
    simp [e]
  refine ((total h).mono ?_).congr ?_
  · simp
  intro i
  conv_rhs => rw [← eq (v i),map_sum]
  simp only [WithLp.ofLp_sum,Finset.sum_apply,map_smul,PiLp.smul_apply,smul_eq_mul,mul_comm]

theorem linear_cost (v : ι → Space) (flat : Flat p q x L) (j : Fin 3) :
    Cost v (fun i => fderiv ℝ (field p q) x (v i) j) (6*slope p q x / (2:ℝ)^L) := by
  apply (operator v _ j).mono
  rw [le_div_iff₀ (by positivity)]
  unfold Flat at flat
  linarith only [flat]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFlatField
