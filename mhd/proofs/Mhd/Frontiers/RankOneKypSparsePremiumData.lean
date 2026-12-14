import Mhd.Frontiers.RankOneKypStrictTangentData

/-! The exact benchmark and rational enclosures for the sparse tangent problem.
The storage and the six physical multiplier coordinates come from the collision
certificates. The off-diagonal multiplier coordinates are doubled. -/

namespace Mhd.RankOneKypSparsePremium

open RankOneKypStrictTangent (multiplier driftAt penalty penalty_eq)

open Matrix RankOneKypCollisionBase RankOneKypLowerCertificates RankOneKypGrowthData
open RankOneKypJointDual RankOneKypJointDualData RankOneKypRecoveryBounds
open RankOneKypJointVariation RankOneKypPerspective

noncomputable section

set_option maxHeartbeats 1200000 in
theorem penalty_entries (r : Root) :
    penalty r =
      let a := (27/25 : ℝ) + 3/4*r.x^2
      let b := (48/25 : ℝ) + 27/4*r.y^2
      let f := (3/4 : ℝ)*r.x*r.w + 27/4*r.z*r.y
      let g := (3/4 : ℝ)*r.x*r.z + 27/4*r.w*r.y
      !![a+27/4*r.z^2, 9/5*r.x, 9/2*r.z, f;
         9/5*r.x, a+27/4*r.w^2, g, 9/2*r.w;
         9/2*r.z, g, b+3/4*r.z^2, 36/5*r.y;
         f, 9/2*r.w, 36/5*r.y, b+3/4*r.w^2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [penalty_eq, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Fin.sum_univ_four, transpose_apply] <;>
    norm_num [storage, Root.point, lowerProjector, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, cons_val_two, cons_val_three, diagonal_apply, Fin.ext_iff] <;> ring

theorem speed_entries (r : Root) :
    driftAt r =
      let c := (15/4 : ℝ)
      let f := c*r.z*r.y
      let g := c*r.w*r.y
      !![1+c*r.z^2, 0, 0, f; 0, 1+c*r.w^2, g, 0;
         0, g, -7/5+c*r.y^2, 0; f, 0, 0, -7/5+c*r.y^2] := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := r.zero_entries
  simp only [ReducedPoint.p1, ReducedPoint.p2, ReducedPoint.p3, ReducedPoint.p4,
    ReducedPoint.p14, ReducedPoint.p23, Root.point] at h₁ h₂ h₃ h₄ h₅ h₆
  rw [driftAt, centered_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [ratioVariation, RankOneKypJointVariation.commutator, scaledSkew, Root.point,
      Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_four, cons_val_two,
      cons_val_three] <;> linarith only [h₁,h₂,h₃,h₄,h₅,h₆]

def penaltyCenter : Mat4 :=
  !![1.801735, 0.332619, 1.445121, -0.465531;
     0.332619, 1.185782, -0.118604, 0.490423;
     1.445121, -0.118604, 2.329199, -1.596441;
     -0.465531, 0.490423, -1.596441, 2.260760]

def speedCenter : Mat4 :=
  !![1.386736, 0, 0, -0.267020; 0, 1.044540, -0.090617, 0;
     0, -0.090617, -1.215638, 0; -0.267020, 0, 0, -1.215638]

private theorem product_box {a b l m : ℝ}
    (ha : l/10^6 < a ∧ a < (l+1)/10^6) (hb : m/10^6 < b ∧ b < (m+1)/10^6)
    (hl : 0 ≤ l) (hm : 0 ≤ m) :
    (l/10^6)*(m/10^6) ≤ a*b ∧ a*b ≤ ((l+1)/10^6)*((m+1)/10^6) := by
  have h₁ : 0 ≤ l/10^6 := by positivity
  have h₂ : 0 ≤ m/10^6 := by positivity
  exact ⟨mul_le_mul ha.1.le hb.1.le h₂ (h₁.trans ha.1.le),
    mul_le_mul ha.2.le hb.2.le (h₂.trans hb.1.le) ((h₁.trans ha.1.le).trans ha.2.le)⟩

set_option maxHeartbeats 2000000 in
theorem entry_enclosures (r : Root) (i j : Fin 4) :
    |penaltyCenter i j - penalty r i j| ≤ 1/50000 ∧
    |speedCenter i j - driftAt r i j| ≤ 1/50000 := by
  have hx : 184788/10^6 < r.x ∧ r.x < (184788+1)/10^6 := by
    constructor <;> linarith only [r.x_bounds.1, r.x_bounds.2]
  have hz : 321137/10^6 < r.z ∧ r.z < (321137+1)/10^6 := by
    constructor <;> linarith only [r.z_bounds.1, r.z_bounds.2]
  have hw : 108982/10^6 < r.w ∧ r.w < (108982+1)/10^6 := by
    constructor <;> linarith only [r.w_bounds.1, r.w_bounds.2]
  have hy : 221727/10^6 < -r.y ∧ -r.y < (221727+1)/10^6 := by
    constructor <;> linarith only [r.y_bounds.1, r.y_bounds.2]
  obtain ⟨xx,xx'⟩ := product_box hx hx (by norm_num) (by norm_num)
  obtain ⟨zz,zz'⟩ := product_box hz hz (by norm_num) (by norm_num)
  obtain ⟨ww,ww'⟩ := product_box hw hw (by norm_num) (by norm_num)
  obtain ⟨yy,yy'⟩ := product_box hy hy (by norm_num) (by norm_num)
  obtain ⟨xz,xz'⟩ := product_box hx hz (by norm_num) (by norm_num)
  obtain ⟨xw,xw'⟩ := product_box hx hw (by norm_num) (by norm_num)
  obtain ⟨zy,zy'⟩ := product_box hz hy (by norm_num) (by norm_num)
  obtain ⟨wy,wy'⟩ := product_box hw hy (by norm_num) (by norm_num)
  rw [penalty_entries, speed_entries]
  fin_cases i <;> fin_cases j <;>
    norm_num [penaltyCenter, speedCenter, cons_val_two, cons_val_three, abs_le] <;>
    repeat' constructor
  all_goals linarith only [hx.1,hx.2,hz.1,hz.2,hw.1,hw.2,hy.1,hy.2,
    xx,xx',zz,zz',ww,ww',yy,yy',xz,xz',xw,xw',zy,zy',wy,wy']

theorem multiplier_enclosure (r : Root) (i j : Fin 4) :
    |blockWeight physicalWeightCenter i j - multiplier r i j| ≤ 1/1000 := by
  have hw (k : Fin 6) : |physicalWeightCenter k - weights r k| ≤ 1/1000 := by
    rw [abs_sub_comm]
    exact physical_weights_bounds r k
  have hoff (k : Fin 6) : |physicalWeightCenter k / 2 - weights r k / 2| ≤ 1/1000 := by
    rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [hw k]
  fin_cases i <;> fin_cases j <;>
    simp only [multiplier, blockWeight, of_apply] <;> first | exact hw _ | exact hoff _ | norm_num

end
end Mhd.RankOneKypSparsePremium
