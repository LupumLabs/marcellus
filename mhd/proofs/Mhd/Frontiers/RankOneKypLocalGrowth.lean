import Mhd.Frontiers.RankOneKypSparseGrowth
import Mhd.Frontiers.RankOneKypStorageRigidity

/-! Finite-radius growth in all storage and rotation coordinates at the collision. -/

namespace Mhd.RankOneKypLocalGrowth

open Matrix RankOneKypTraceGap RankOneKypRecoveryBounds RankOneKypRecoveryArcs
open RankOneKypCollisionBase RankOneKypLowerCertificates RankOneKypStorageRigidity
open RankOneKypOuterProjection RankOneKypGrowthData RankOneKypSparseGrowth
open RankOneKypGrowthCertificate
open RankOneKypWitness (StrictFeasible)

noncomputable section

/-- Squared distance with the two rotations scaled by the lower frequency. -/
def scaledDistSq (r : Root) (U : Mat4) (a b W ρ : ℝ) : ℝ :=
  entrySq (U - storage r.point) + (W*a-r.A)^2 + (W*b-r.B)^2 + (W-r.W)^2 + (ρ-1)^2

/-- Squared distance in the original physical variables. -/
def physicalDistSq (r : Root) (U : Mat4) (a b W ρ : ℝ) : ℝ :=
  entrySq (U - storage r.point) + (a-r.A/r.W)^2 + (b-r.B/r.W)^2 + (W-r.W)^2 + (ρ-1)^2

private theorem projected_endpoint_eq (U : Mat4) (a b ρ : ℝ) {W : ℝ}
    (hW : 0 < W) (q : ℝ) :
    endpoint (ofStorage U a b W ρ) q =
      pencil (storage (ofStorage U a b W ρ)) a b (q * W) (4 / 3) := by
  let p := ofStorage U a b W ρ
  have ha : p.A / p.W = a := by change W * a / W = a; field_simp
  have hb : p.B / p.W = b := by change W * b / W = b; field_simp
  change endpoint p q = pencil (storage p) a b (q * p.W) (4 / 3)
  rw [← ha, ← hb, terminal_pencil_eq_blocks p (show p.W ≠ 0 from hW.ne')]
  rfl

private theorem sq_le_of_dist (r : Root) (p : ReducedPoint) (i : Fin 7) :
    (displacement r p i)^2 ≤ distSq r p :=
  Finset.single_le_sum (f := fun j => (displacement r p j)^2)
    (fun j _ => sq_nonneg (displacement r p j)) (Finset.mem_univ i)

private theorem abs_le_of_sq_le {x R : ℝ} (hR : 0 ≤ R) (h : x^2 ≤ R^2) : |x| ≤ R := by
  simpa only [abs_of_nonneg hR] using sq_le_sq.mp h

/-- A midpoint Gram certificate bounds the physical trace, inward ratio, and full squared
distance by the cost gap on the scaled-coordinate ball. -/
theorem scaled_growth_of_replay (r : Root) {G : Matrix (Fin 7) (Fin 7) ℝ}
    (hG : MidpointGramCheck G) {U : Mat4} {a b W ρ : ℝ}
    (hf : TerminalFeasible U a b W ρ)
    (hball : scaledDistSq r U a b W ρ ≤ (1 / 1000 : ℝ)^2) :
    3 * trace (pencil U a b W (4 / 3)) + 6 * (ρ - 1) +
      scaledDistSq r U a b W ρ / 32 ≤ (ofStorage U a b W ρ).cost - r.point.cost := by
  let p := ofStorage U a b W ρ
  let d := ρ - 1
  have hdf : scaledDistSq r U a b W ρ =
      2 * ((p.x-r.x)^2 + (p.z-r.z)^2 + (p.w-r.w)^2 + (p.y-r.y)^2) +
        entrySq (forgotten U) + (p.A-r.A)^2 + (p.B-r.B)^2 + (p.W-r.W)^2 + d^2 := by
    unfold scaledDistSq
    rw [storageSq_decomp hf.symmetric r.point a b W ρ, storageSq_eq]
    rfl
  have hs := distSq_eq r p
  have he := entrySq_nonneg (forgotten U)
  have hrlo : 0 ≤ d := sub_nonneg.mpr hf.rho_lower
  have hD₀ : distSq r p ≤ scaledDistSq r U a b W ρ := by
    linarith only [hdf, hs, he, sq_nonneg (p.x-r.x), sq_nonneg (p.z-r.z),
      sq_nonneg (p.w-r.w), sq_nonneg (p.y-r.y), sq_nonneg d]
  have hD₁ : scaledDistSq r U a b W ρ ≤ 2 * distSq r p + entrySq (forgotten U) + d^2 := by
    linarith only [hdf, hs, sq_nonneg (p.A-r.A), sq_nonneg (p.B-r.B), sq_nonneg (p.W-r.W)]
  have hd : d^2 ≤ (1 / 1000 : ℝ)^2 := by
    linarith only [hball, hdf, he, sq_nonneg (p.x-r.x), sq_nonneg (p.z-r.z), sq_nonneg (p.w-r.w),
      sq_nonneg (p.y-r.y), sq_nonneg (p.A-r.A), sq_nonneg (p.B-r.B), sq_nonneg (p.W-r.W)]
  have hrhi : d ≤ 1 / 1000 := by
    simpa only [abs_of_nonneg hrlo] using abs_le_of_sq_le (by norm_num) hd
  have hsmall := hD₀.trans hball
  have hc (i : Fin 7) : |displacement r p i| ≤ 1 / 1000 :=
    abs_le_of_sq_le (by norm_num) ((sq_le_of_dist r p i).trans hsmall)
  have hA := abs_le.mp (hc 4)
  have hB := abs_le.mp (hc 5)
  have hW := abs_le.mp (hc 6)
  have hz := abs_le.mp (hc 1)
  have hw := abs_le.mp (hc 2)
  have hy := abs_le.mp (hc 3)
  change -(1/1000 : ℝ) ≤ p.A-r.A ∧ p.A-r.A ≤ 1/1000 at hA
  change -(1/1000 : ℝ) ≤ p.B-r.B ∧ p.B-r.B ≤ 1/1000 at hB
  change -(1/1000 : ℝ) ≤ W-r.W ∧ W-r.W ≤ 1/1000 at hW
  change -(1/1000 : ℝ) ≤ p.z-r.z ∧ p.z-r.z ≤ 1/1000 at hz
  change -(1/1000 : ℝ) ≤ p.w-r.w ∧ p.w-r.w ≤ 1/1000 at hw
  change -(1/1000 : ℝ) ≤ p.y-r.y ∧ p.y-r.y ≤ 1/1000 at hy
  have hleft := projected_endpoint_eq U a b ρ hf.w_pos 1
  rw [one_mul] at hleft
  have hright := projected_endpoint_eq U a b ρ hf.w_pos ρ
  rw [mul_comm ρ W] at hright
  change endpoint p 1 = _ at hleft
  change endpoint p p.ρ = _ at hright
  have hFp : (endpoint p 1).PosSemidef :=
    hleft.symm ▸ projected_pencil_posSemidef hf.symmetric hf.pencil_w
  have hFv : (endpoint p p.ρ).PosSemidef :=
    hright.symm ▸ projected_pencil_posSemidef hf.symmetric hf.pencil_v
  have hg := sparse_growth_of_replay r p hG hsmall hrlo hrhi hFp hFv
  have htrace : trace (endpoint p 1) ≤ 1 := by
    rw [endpoint_trace]
    nlinarith only [sq_nonneg p.z, sq_nonneg p.w, sq_nonneg p.y]
  have hE := rigidity hf.symmetric hf.pencil_w
    ⟨by linarith only [hA.1, r.A_bounds.1], by linarith only [hA.2, r.A_bounds.2]⟩
    ⟨by linarith only [hB.1, r.B_bounds.1], by linarith only [hB.2, r.B_bounds.2]⟩
    ⟨by linarith only [hW.1, r.W_bounds.1], by linarith only [hW.2, r.W_bounds.2]⟩
    (abs_le.mpr ⟨by linarith only [hz.1, r.z_bounds.1], by linarith only [hz.2, r.z_bounds.2]⟩)
    (abs_le.mpr ⟨by linarith only [hw.1, r.w_bounds.1], by linarith only [hw.2, r.w_bounds.2]⟩)
    (abs_le.mpr ⟨by linarith only [hy.1, r.y_bounds.1], by linarith only [hy.2, r.y_bounds.2]⟩)
    (hleft ▸ htrace)
  have hτ := trace_le (ρ := ρ) hf.symmetric (a := a) (b := b) (W := W)
  rw [← hleft] at hE hτ
  have hd₂ := mul_le_mul_of_nonneg_right hrhi hrlo
  change 7 * trace (endpoint p 1) + 7 * d + 3 * distSq r p ≤ p.cost - r.point.cost at hg
  change 3 * trace (pencil U a b W (4 / 3)) + 6 * d +
    scaledDistSq r U a b W ρ / 32 ≤ p.cost - r.point.cost
  have hs₀ : 0 ≤ distSq r p := by
    unfold distSq sqNorm
    exact Finset.sum_nonneg fun j _ => sq_nonneg (displacement r p j)
  linarith only [hD₁, hE, hτ, hd₂, hg, hFp.trace_nonneg, hs₀, hrlo]

/-- Every full terminal feasible point on the rational scaled-coordinate ball
pays for the physical trace, inward ratio, and full squared distance. -/
theorem scaled_growth (r : Root) {U : Mat4} {a b W ρ : ℝ}
    (hf : TerminalFeasible U a b W ρ)
    (hball : scaledDistSq r U a b W ρ ≤ (1 / 1000 : ℝ)^2) :
    3 * trace (pencil U a b W (4 / 3)) + 6 * (ρ - 1) +
      scaledDistSq r U a b W ρ / 32 ≤ (ofStorage U a b W ρ).cost - r.point.cost := by
  obtain ⟨G, hG⟩ := exists_midpointGramCheck
  exact scaled_growth_of_replay r hG hf hball

private theorem chart_scalar {W W₀ v v₀ : ℝ}
    (hW : 1 ≤ W ∧ W ≤ 2) (hv : |v₀| ≤ 1) :
    (W*v-W₀*v₀)^2 ≤ 8*(v-v₀)^2 + 2*(W-W₀)^2 ∧
    (v-v₀)^2 ≤ 2*(W*v-W₀*v₀)^2 + 2*(W-W₀)^2 := by
  have hW₀ : 0 ≤ W := by linarith only [hW.1]
  have hW₂ := (sq_le_sq₀ hW₀ (by norm_num : (0 : ℝ) ≤ 2)).2 hW.2
  have hW₁ := (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 1) hW₀).2 hW.1
  have hv₂ : v₀^2 ≤ 1^2 := sq_le_sq' (abs_le.mp hv).1 (abs_le.mp hv).2
  have ha := mul_le_mul_of_nonneg_right hW₂ (sq_nonneg (v-v₀))
  have hb := mul_le_mul_of_nonneg_right hv₂ (sq_nonneg (W-W₀))
  have hc := mul_le_mul_of_nonneg_right hW₁ (sq_nonneg (v-v₀))
  constructor
  · nlinarith only [ha, hb, sq_nonneg (W*(v-v₀)-v₀*(W-W₀))]
  · nlinarith only [hb, hc, sq_nonneg ((W*v-W₀*v₀)+v₀*(W-W₀))]

private theorem chart_bounds (r : Root) (U : Mat4) (a b W ρ : ℝ) (hW : 1 ≤ W ∧ W ≤ 2) :
    scaledDistSq r U a b W ρ ≤ 8 * physicalDistSq r U a b W ρ ∧
      physicalDistSq r U a b W ρ ≤ 5 * scaledDistSq r U a b W ρ := by
  have ha : |r.A/r.W| ≤ 1 := by
    rw [abs_of_pos (div_pos r.A_pos r.W_pos)]
    exact (div_le_iff₀ r.W_pos).2 (by linarith only [r.A_bounds.2, r.W_bounds.1])
  have hb : |r.B/r.W| ≤ 1 := by
    rw [abs_of_pos (div_pos r.B_pos r.W_pos)]
    exact (div_le_iff₀ r.W_pos).2 (by linarith only [r.B_bounds.2, r.W_bounds.1])
  have haa := chart_scalar (W₀ := r.W) (v := a) hW ha
  have hbb := chart_scalar (W₀ := r.W) (v := b) hW hb
  have hA : r.W * (r.A / r.W) = r.A := by field_simp [r.W_pos.ne']
  have hB : r.W * (r.B / r.W) = r.B := by field_simp [r.W_pos.ne']
  rw [hA] at haa
  rw [hB] at hbb
  unfold scaledDistSq physicalDistSq
  have hE := entrySq_nonneg (U - storage r.point)
  constructor
  · linarith only [haa.1, hbb.1, hE, sq_nonneg (W-r.W), sq_nonneg (ρ-1)]
  · linarith only [haa.2, hbb.2, hE, sq_nonneg (W*a-r.A), sq_nonneg (W*b-r.B), sq_nonneg (ρ-1)]

/-- A midpoint Gram certificate gives the growth bound on the physical-coordinate ball. -/
theorem physical_growth_of_replay (r : Root) {G : Matrix (Fin 7) (Fin 7) ℝ}
    (hG : MidpointGramCheck G) {U : Mat4} {a b W ρ : ℝ}
    (hf : TerminalFeasible U a b W ρ)
    (hball : physicalDistSq r U a b W ρ ≤ (1 / 10000 : ℝ)^2) :
    3 * trace (pencil U a b W (4 / 3)) + 6 * (ρ - 1) +
      physicalDistSq r U a b W ρ / 160 ≤ (ofStorage U a b W ρ).cost - r.point.cost := by
  have hsq : (W-r.W)^2 ≤ (1/10000 : ℝ)^2 := by
    unfold physicalDistSq at hball
    linarith only [hball, entrySq_nonneg (U-storage r.point), sq_nonneg (a-r.A/r.W),
      sq_nonneg (b-r.B/r.W), sq_nonneg (ρ-1)]
  have hWd := abs_le.mp (abs_le_of_sq_le (by norm_num) hsq)
  have hW : 1 ≤ W ∧ W ≤ 2 :=
    ⟨by linarith only [hWd.1, r.W_bounds.1], by linarith only [hWd.2, r.W_bounds.2]⟩
  obtain ⟨hA, hP⟩ := chart_bounds r U a b W ρ hW
  have hg := scaled_growth_of_replay r hG hf (by linarith only [hA, hball])
  linarith only [hg, hP]

/-- The physical-coordinate ball lies inside the scaled-coordinate ball. -/
theorem physical_growth (r : Root) {U : Mat4} {a b W ρ : ℝ}
    (hf : TerminalFeasible U a b W ρ)
    (hball : physicalDistSq r U a b W ρ ≤ (1 / 10000 : ℝ)^2) :
    3 * trace (pencil U a b W (4 / 3)) + 6 * (ρ - 1) +
      physicalDistSq r U a b W ρ / 160 ≤ (ofStorage U a b W ρ).cost - r.point.cost := by
  obtain ⟨G, hG⟩ := exists_midpointGramCheck
  exact physical_growth_of_replay r hG hf hball

/-- A distinct feasible point in the physical ball has strictly larger cost. -/
theorem cost_gt_of_pos_distance (r : Root) {U : Mat4} {a b W ρ : ℝ}
    (hf : TerminalFeasible U a b W ρ)
    (hball : physicalDistSq r U a b W ρ ≤ (1 / 10000 : ℝ)^2)
    (hpos : 0 < physicalDistSq r U a b W ρ) :
    r.point.cost < (ofStorage U a b W ρ).cost := by
  linarith only [physical_growth r hf hball, hf.pencil_w.trace_nonneg, hf.rho_lower, hpos]

/-- Original strict points obey the same lower bound using the terminal trace. -/
theorem strict_physical_growth (r : Root) {U : Mat4} {a b W ρ t m : ℝ}
    (hf : StrictFeasible U a b W ρ t m)
    (hball : physicalDistSq r U a b W ρ ≤ (1 / 10000 : ℝ)^2) :
    3 * trace (pencil U a b W (4 / 3)) + 6 * (ρ - 1) +
      physicalDistSq r U a b W ρ / 160 ≤ (ofStorage U a b W ρ).cost - r.point.cost :=
  physical_growth r ⟨hf.w_pos, hf.rho_lower.le, hf.rho_upper, hf.storage_lower.posSemidef,
    hf.storage_upper.posSemidef,
    pencil_terminal_of_posSemidef hf.t_lower hf.t_upper.le hf.pencil_w_posSemidef,
    pencil_terminal_of_posSemidef hf.t_lower hf.t_upper.le hf.pencil_v_posSemidef⟩ hball

end
end Mhd.RankOneKypLocalGrowth
