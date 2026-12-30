import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetFrame

/-! # The common real chart contains a specified ball

At transverse scale r the physical ball of radius rη/6 is inside the
unit coordinate box. A smaller ball reduces every coordinate bound by
the same factor. Only the axial reduction is needed for the count.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetChart

open BranchJetFrame BranchFormGradient BranchFlatMoment

set_option autoImplicit false
noncomputable section

variable {η r : ℝ} {c x : Space}

def across (F : Frame) (v : Space) : ℝ := (v 1 - F.a 0 * v 0) / F.b 0

def axial (F : Frame) (v : Space) : ℝ := v 2 - F.a 1 * v 0 - F.b 1 * across F v

def solve (F : Frame) (η : ℝ) (v : Space) : Space :=
  !₂[axial F v / η,v 0,across F v]

def coords (F : Frame) (η r : ℝ) (c x : Space) : Space := solve F η (r⁻¹ • (x-c))

def radius (η r : ℝ) := r*η/6

theorem second (F : Frame) (v : Space) : |across F v| ≤ 4*‖v‖ := by
  have gap := F.clear
  have val (i) : |v i| ≤ ‖v‖ := by rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le _ _
  have a : |F.a 0 * v 0| ≤ ‖v‖ := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (F.small 0)).trans (val 0)
  rw [across,abs_div,div_le_iff₀ (by linarith only [gap])]
  linarith only [abs_sub (v 1) (F.a 0 * v 0),val 1,a,
    mul_le_mul_of_nonneg_left gap (norm_nonneg v)]

theorem main (F : Frame) (v : Space) : |axial F v| ≤ 6*‖v‖ := by
  have val (i) : |v i| ≤ ‖v‖ := by rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le _ _
  have a : |F.a 1 * v 0| ≤ ‖v‖ := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (F.small 1)).trans (val 0)
  have b : |F.b 1 * across F v| ≤ 4*‖v‖ := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (F.short 1)).trans (second F v)
  apply (abs_sub ..).trans
  linarith only [a,b,val 2,abs_sub (v 2) (F.a 1 * v 0)]

theorem bound (F : Frame) (lo : 0 < η) (hi : η ≤ 1) (v : Space) (j : Fin 3) :
    |solve F η v j| ≤ 6*‖v‖/η := by
  have big := mul_le_of_le_one_right (norm_nonneg v) hi
  fin_cases j
  · change |axial F v / η| ≤ _
    rw [abs_div,abs_of_pos lo]
    exact div_le_div_of_nonneg_right (main F v) lo.le
  · change |v 0| ≤ _
    rw [← Real.norm_eq_abs]
    refine (PiLp.norm_apply_le v 0).trans ((le_div_iff₀ lo).mpr ?_)
    linarith only [big,norm_nonneg v]
  change |across F v| ≤ _
  refine (second F v).trans ((le_div_iff₀ lo).mpr ?_)
  linarith only [big,norm_nonneg v]

theorem ball (F : Frame) (lo : 0 < η) (hi : η ≤ 1) (rp : 0 < r) (j : Fin 3) :
    |coords F η r c x j| ≤ dist c x / radius η r := by
  apply (bound F lo hi _ j).trans_eq
  rw [norm_smul,Real.norm_of_nonneg (by positivity),← dist_eq_norm,dist_comm,radius]
  field_simp

theorem realize (F : Frame) (lo : 0 < η) (v : Space) (j : Fin 3) :
    tilt F η (solve F η v) j = v j := by
  have nz := abs_pos.mp ((by norm_num : (0:ℝ) < 1/2).trans_le F.clear)
  fin_cases j
  · change v 0 * 1 + across F v * 0 +
      (if (0 : Fin 3) = 2 then η * (axial F v / η) else 0) = v 0
    rw [if_neg (by decide),mul_one,mul_zero,add_zero,add_zero]
  · change v 0 * F.a 0 + across F v * F.b 0 +
      (if (1 : Fin 3) = 2 then η * (axial F v / η) else 0) = v 1
    rw [if_neg (by decide),across,div_mul_cancel₀ _ nz,add_zero]
    ring
  change v 0 * F.a 1 + across F v * F.b 1 +
    (if (2 : Fin 3) = 2 then η * (axial F v / η) else 0) = v 2
  rw [if_pos rfl,mul_div_cancel₀ _ lo.ne',axial]
  ring

theorem physical (F : Frame) (lo : 0 < η) (rp : 0 < r) (c x : Space) :
    c + (3*r) • sample F η (coords F η r c x) = x := by
  have eq : sample F η (coords F η r c x) = (3:ℝ)⁻¹ • (r⁻¹ • (x-c)) := by
    ext j
    change tilt F η (solve F η (r⁻¹ • (x-c))) j / 3 = _
    simp only [realize F lo,PiLp.smul_apply,smul_eq_mul,inv_mul_eq_div]
  rw [eq,mul_smul,smul_comm r,smul_inv_smul₀ rp.ne',smul_inv_smul₀ (by norm_num),
    add_sub_cancel]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetChart
