import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchMoment

/-! # Stability of the angular factor

Three changes of unit vector by at most 2ε each cost at most 256ε
in the angular factor of the mixed second derivative. The estimate
applies both to a source ray viewed from a nearby point and to the
two normalized forward directions of the fold test.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchAngle

open NormedSpace BranchCone BranchMoment
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {u v w e U V W : Space} {ε : ℝ} {d : ℕ}

/-- Sine bound for the forward cone. -/
def width (d : ℕ) : ℝ := ((2:ℝ)^d)⁻¹

theorem positive (d : ℕ) : 0 < width d := by unfold width; positivity

theorem ray (hu : u ≠ 0) (hv : v ≠ 0) (le : ‖u-v‖ ≤ ε * ‖v‖) :
    ‖normalize u - normalize v‖ ≤ 2*ε := by
  have nv := norm_pos_iff.mpr hv
  have eq : ‖v‖ • (normalize u - normalize v) =
      (‖v‖ - ‖u‖) • normalize u + (u-v) := by
    rw [smul_sub,sub_smul,norm_smul_normalize,norm_smul_normalize]
    abel
  have bd := norm_add_le ((‖v‖ - ‖u‖) • normalize u) (u-v)
  rw [← eq,norm_smul,norm_smul,norm_normalize hu,mul_one,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_pos nv,abs_sub_comm] at bd
  apply le_of_mul_le_mul_left _ nv
  linarith only [bd,le,abs_norm_sub_norm_le u v]

theorem nonzero (h : Forward e d v) : v ≠ 0 := by
  intro eq
  have := h.1
  simp [eq] at this

theorem direction (unit : ‖e‖ = 1) (h : Forward e d v) :
    ‖normalize v - e‖ ≤ 2 * width d := by
  have ne : e ≠ 0 := norm_pos_iff.mp (unit.trans_gt zero_lt_one)
  have hd : ‖⟪e,v⟫ • e - v‖ ≤ width d * ‖v‖ := by
    rw [norm_sub_rev,width,inv_mul_eq_div,le_div_iff₀ (by positivity),mul_comm]
    exact h.2
  have le := ray (smul_ne_zero h.1.ne' ne) (nonzero h) hd
  have eq : NormedSpace.normalize e = e := by rw [NormedSpace.normalize,unit,inv_one,one_smul]
  rw [normalize_smul_of_pos h.1,eq,norm_sub_rev] at le
  exact le

private theorem inner_one (a : ‖u‖ = 1) (b : ‖v‖ = 1) : |⟪u,v⟫| ≤ 1 :=
  (abs_real_inner_le_norm _ _).trans_eq (by rw [a,b,one_mul])

private theorem inner_change (h : ‖v‖ = 1) (k : ‖U‖ = 1)
    (a : ‖u-U‖ ≤ 2*ε) (b : ‖v-V‖ ≤ 2*ε) : |⟪u,v⟫ - ⟪U,V⟫| ≤ 4*ε := by
  have e : ⟪u,v⟫ - ⟪U,V⟫ = ⟪u-U,v⟫ + ⟪U,v-V⟫ := by rw [inner_sub_left,inner_sub_right]; ring
  rw [e]
  apply (abs_add_le _ _).trans
  have le := add_le_add (abs_real_inner_le_norm (u-U) v) (abs_real_inner_le_norm U (v-V))
  rw [h,k,one_mul,mul_one] at le
  linarith

private theorem mul_change {a b c d : ℝ} (hb : |b| ≤ 1) (hc : |c| ≤ 1) :
    |a*b-c*d| ≤ |a-c| + |b-d| := by
  rw [show a*b-c*d = (a-c)*b + c*(b-d) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hb)
    (mul_le_of_le_one_left (abs_nonneg _) hc)

private theorem formula {a b c A B C : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (hc : |c| ≤ 1) (hA : |A| ≤ 1) (da : |a-A| ≤ 4*ε) (db : |b-B| ≤ 4*ε)
    (dc : |c-C| ≤ 4*ε) :
    |(15*a^2*b - 3*(b+2*a*c)) - (15*A^2*B - 3*(B+2*A*C))| ≤ 256*ε := by
  have hAA : |A*A| ≤ 1 := by
    rw [abs_mul]
    exact mul_le_one₀ hA (abs_nonneg _) hA
  have aa := mul_change (a := a) (d := A) ha hA
  have triple := mul_change (a := a*a) (d := B) hb hAA
  have pair := mul_change (a := a) (d := C) hc hA
  have pos := abs_nonneg (a-A)
  rw [sq,sq]
  apply abs_le.mpr
  constructor <;> linarith only [pos,da,db,dc,aa,(abs_le.mp triple).1,(abs_le.mp triple).2,
    (abs_le.mp pair).1,(abs_le.mp pair).2,(abs_le.mp db).1,(abs_le.mp db).2]

theorem change (a : ‖u‖ = 1) (b : ‖v‖ = 1) (c : ‖w‖ = 1) (a' : ‖U‖ = 1)
    (b' : ‖V‖ = 1) (c' : ‖W‖ = 1) (du : ‖u-U‖ ≤ 2*ε) (dv : ‖v-V‖ ≤ 2*ε)
    (dw : ‖w-W‖ ≤ 2*ε) : |angular u v w - angular U V W| ≤ 256*ε := by
  simp only [angular,b,b',one_pow,one_mul]
  exact formula (inner_one a b) (inner_one c a) (inner_one c b) (inner_one a' b')
    (inner_change b a' du dv) (inner_change a c' dw du) (inner_change b c' dw dv)

theorem bounded (a : ‖u‖ = 1) (b : ‖v‖ = 1) (c : ‖w‖ = 1) : |angular u v w| ≤ 24 := by
  have h := inner_one a b
  have h2 := mul_le_one₀ h (abs_nonneg _) h
  have h3 := mul_le_one₀ h2 (abs_nonneg _) (inner_one c a)
  have hc := mul_le_one₀ h (abs_nonneg _) (inner_one c b)
  rw [angular,b,one_pow,one_mul]
  apply (abs_sub _ _).trans
  rw [abs_mul (3:ℝ),abs_of_pos (by norm_num : (0:ℝ) < 3)]
  apply (add_le_add_right (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num :
    (0:ℝ) ≤ 3)) _).trans
  rw [sq,abs_mul,abs_mul,abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 15),
    abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith only [h3,hc,inner_one c a]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchAngle
