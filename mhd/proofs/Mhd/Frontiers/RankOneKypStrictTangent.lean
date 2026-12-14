import Mhd.Frontiers.RankOneKypStrictTangentData

/-! The collision derivative and the extra storage directions for the strict pencil.
The frequency column is detected by the existing exact stationary multiplier.
This permits an analytic rank proof with the retained z coordinate frozen. -/

namespace Mhd.RankOneKypStrictTangent

open Matrix RankOneKypCollisionBase RankOneKypLowerCertificates RankOneKypRecoveryBounds
open RankOneKypJointDual RankOneKypJointDualData RankOneKypJointVariation
open RankOneKypGrowthData RankOneKypGrowthMargins RankOneKypPerspective RankOneKypTraceGap
open scoped MatrixOrder

noncomputable section

def variation (r : Root) : Direction → Mat4 := lowerVariation (centered r.point) r.A r.B r.W

def cost (r : Root) (d : Direction) : ℝ := 128 * r.W * normalizedCostVariation r.W d

theorem stationarity (r : Root) (d : Direction) (hs : d.Q.IsSymm) :
    trace (multiplier r * variation r d) = 128 * r.W * d.W := by
  obtain ⟨hx, hz, hw, hy, ha, hb, hW⟩ := combined_stationary r
  rw [multiplier, trace_blockWeight, variation, lowerVariation, (centered_symm r.point).eq,
    hs.eq, centered_eq]
  simp [weights, Root.point, RankOneKypJointVariation.commutator, scaledSkew,
    lowerProjector, mul_apply, vecMul, dotProduct, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_four, cons_val_two, cons_val_three, diagonal_apply,
    hs.apply 0 1, hs.apply 0 2, hs.apply 1 3, hs.apply 2 3]
  linear_combination (128 * r.W) * ((d.Q 0 1) * hx + (d.Q 0 2) * hz + (d.Q 1 3) * hw +
    (d.Q 2 3) * hy + d.A * ha + d.B * hb + d.W * hW)

/-- Retained storage x,w,y, scaled rotations A,B and frequency, in this order. -/
def minor (r : Root) : Matrix (Fin 6) (Fin 6) ℝ :=
  let k : ℝ := 15 / 4
  !![-4*r.A, 0, 0, -4*r.x, 0, 4*r.z;
      4*r.A, -2*k*r.w, 0, 4*r.x, 0, 0;
      0, 0, -4*r.B-2*k*r.y, 0, -4*r.y, -4*r.z;
      0, 0, 4*r.B-2*k*r.y, 0, 4*r.y, 0;
      0, -2*r.A, 2*r.W-k*r.z, -2*r.w, 2*r.z, 2*r.y;
      -2*r.W, -2*r.B-k*r.y, -k*r.w, 2*r.z, -2*r.w, -2*r.x]

private theorem cons_val_five {α : Type*} {n : ℕ} (x : α) (u : Fin (n + 5) → α) :
    vecCons x u 5 = vecHead (vecTail (vecTail (vecTail (vecTail u)))) := rfl

attribute [local simp] sum_fin_six cons_val_two cons_val_three cons_val_four
  cons_val_five vecHead vecTail

private theorem minor_injective (r : Root) {v : Fin 6 → ℝ} (h : minor r *ᵥ v = 0) : v = 0 := by
  have hf : v 5 = 0 := by
    have hp : combined r ⬝ᵥ (minor r *ᵥ v) = v 5 := by
      obtain ⟨hx, _, hw, hy, ha, hb, hW⟩ := combined_stationary r
      norm_num [minor, mulVec, dotProduct]
      linear_combination v 0 * hx + v 1 * hw + v 2 * hy + v 3 * ha + v 4 * hb + v 5 * hW
    rw [h, dotProduct_zero] at hp
    exact hp.symm
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  have h4 := congrFun h 4
  norm_num [minor, mulVec, dotProduct, hf] at h0 h1 h2 h3 h4
  have hw := (mul_eq_zero.mp (show r.w * v 1 = 0 by linarith only [h0, h1])).resolve_left
    r.w_pos.ne'
  have hy := (mul_eq_zero.mp (show r.y * v 2 = 0 by linarith only [h2, h3])).resolve_left
    r.y_neg.ne
  rw [hy] at h3
  have hb := (mul_eq_zero.mp (show r.y * v 4 = 0 by linarith only [h3])).resolve_left r.y_neg.ne
  rw [hw, hy, hb] at h4
  have ha := (mul_eq_zero.mp (show r.w * v 3 = 0 by linarith only [h4])).resolve_left r.w_pos.ne'
  rw [ha] at h0
  have hx := (mul_eq_zero.mp (show r.A * v 0 = 0 by linarith only [h0])).resolve_left r.A_pos.ne'
  funext i
  fin_cases i <;> assumption

theorem minor_surjective (r : Root) (b : Fin 6 → ℝ) : ∃ v, minor r *ᵥ v = b := by
  apply LinearMap.surjective_of_injective (f := (minor r).mulVecLin) _ b
  intro v w h
  apply sub_eq_zero.mp
  apply minor_injective r
  rw [mulVec_sub, sub_eq_zero]
  exact h

def blocks (X : Mat4) : Fin 6 → ℝ :=
  ![X 0 0, X 1 1, X 2 2, X 3 3, X 0 3, X 1 2]

def cross (X : Mat4) : Fin 4 → ℝ := ![X 0 1, X 0 2, X 1 3, X 2 3]

private def assemble (b : Fin 6 → ℝ) (c : Fin 4 → ℝ) : Mat4 :=
  !![b 0, c 0, c 1, b 4; c 0, b 1, b 5, c 2; c 1, b 5, b 2, c 3; b 4, c 2, c 3, b 3]

private theorem assemble_eq {X : Mat4} (hX : X.IsSymm) : assemble (blocks X) (cross X) = X := by
  ext i j
  fin_cases i <;> fin_cases j <;> first | rfl | exact (hX.apply _ _).symm

/-- Off-block part of the derivative from varying only diagonal storage entries. -/
def diagonalImage (r : Root) (u : Fin 4 → ℝ) : Fin 4 → ℝ :=
  let k : ℝ := 15 / 4
  ![2*r.A*(u 0 - u 1), -2*r.W*u 0 + (2*r.W-k*r.z)*u 2, -k*r.w*u 3,
    (2*r.B-k*r.y)*u 2 - (2*r.B+k*r.y)*u 3]

def diagonalLift (r : Root) (c : Fin 4 → ℝ) : Fin 4 → ℝ :=
  let k : ℝ := 15 / 4
  let d₃ := c 2 / (-k*r.w)
  let d₂ := (c 3 + (2*r.B+k*r.y)*d₃) / (2*r.B-k*r.y)
  let d₀ := ((2*r.W-k*r.z)*d₂ - c 1) / (2*r.W)
  ![d₀, d₀ - c 0 / (2*r.A), d₂, d₃]

theorem diagonal_right_inverse (r : Root) (c : Fin 4 → ℝ) :
    diagonalImage r (diagonalLift r c) = c := by
  have ha := r.A_pos.ne'
  have hW := r.W_pos.ne'
  have hw := r.w_pos.ne'
  have hb : 2*r.B - 15/4*r.y ≠ 0 := by linarith only [r.B_pos, r.y_neg]
  funext i
  fin_cases i <;> simp [diagonalImage, diagonalLift, mul_div_cancel₀ _ hb] <;> field_simp
  ring

/-- Original storage restriction on the centered perturbation. -/
def Sparse (d : Direction) : Prop :=
  (∀ i, d.Q i i = 0) ∧ d.Q 0 3 = 0 ∧ d.Q 1 2 = 0

/-- A family allowing the four retained entries and a single fixed diagonal mode. -/
def Extended (u : Fin 4 → ℝ) (d : Direction) : Prop :=
  d.Q 0 3 = 0 ∧ d.Q 1 2 = 0 ∧ ∃ t : ℝ, ∀ i, d.Q i i = t * u i

private def lift (v : Fin 6 → ℝ) (u : Fin 4 → ℝ) (δ : ℝ) : Direction :=
  ⟨!![u 0, v 0, 0, 0; v 0, u 1, 0, v 1; 0, 0, u 2, v 2; 0, v 1, v 2, u 3],
    v 3, v 4, v 5, δ⟩

private theorem lift_symm (v : Fin 6 → ℝ) (u : Fin 4 → ℝ) (δ : ℝ) :
    (lift v u δ).Q.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

local macro "lift_row" j:ident : tactic => `(tactic|
  (fin_cases $j:ident <;>
    simp [Root.point, RankOneKypJointVariation.commutator, scaledSkew, lowerProjector, mul_apply,
      mulVec, vecMul, dotProduct, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.sum_univ_four, diagonal_apply, lift, assemble, minor, diagonalImage] <;> ring))

private theorem variation_row_0 (r : Root) (v : Fin 6 → ℝ) (u : Fin 4 → ℝ) (δ : ℝ) (j : Fin 4) :
    variation r (lift v u δ) 0 j = assemble (minor r *ᵥ v) (diagonalImage r u) 0 j := by
  rw [variation, lowerVariation, (centered_symm r.point).eq, (lift_symm v u δ).eq, centered_eq]
  lift_row j

private theorem variation_row_1 (r : Root) (v : Fin 6 → ℝ) (u : Fin 4 → ℝ) (δ : ℝ) (j : Fin 4) :
    variation r (lift v u δ) 1 j = assemble (minor r *ᵥ v) (diagonalImage r u) 1 j := by
  rw [variation, lowerVariation, (centered_symm r.point).eq, (lift_symm v u δ).eq, centered_eq]
  lift_row j

private theorem variation_row_2 (r : Root) (v : Fin 6 → ℝ) (u : Fin 4 → ℝ) (δ : ℝ) (j : Fin 4) :
    variation r (lift v u δ) 2 j = assemble (minor r *ᵥ v) (diagonalImage r u) 2 j := by
  rw [variation, lowerVariation, (centered_symm r.point).eq, (lift_symm v u δ).eq, centered_eq]
  lift_row j

private theorem variation_row_3 (r : Root) (v : Fin 6 → ℝ) (u : Fin 4 → ℝ) (δ : ℝ) (j : Fin 4) :
    variation r (lift v u δ) 3 j = assemble (minor r *ᵥ v) (diagonalImage r u) 3 j := by
  rw [variation, lowerVariation, (centered_symm r.point).eq, (lift_symm v u δ).eq, centered_eq]
  lift_row j

private theorem variation_lift (r : Root) (v : Fin 6 → ℝ) (u : Fin 4 → ℝ) (δ : ℝ) :
    variation r (lift v u δ) = assemble (minor r *ᵥ v) (diagonalImage r u) := by
  ext i j
  fin_cases i
  · exact variation_row_0 r v u δ j
  · exact variation_row_1 r v u δ j
  · exact variation_row_2 r v u δ j
  · exact variation_row_3 r v u δ j

/-- Every symmetric target is realizable even with z, 03, and 12 fixed.
The required diagonal is independent of the two principal blocks of the target. -/
theorem realize (r : Root) (δ : ℝ) {X : Mat4} (hX : X.IsSymm) {u : Fin 4 → ℝ}
    (hu : diagonalImage r u = cross X) :
    ∃ d : Direction, d.Q.IsSymm ∧ d.ρ = δ ∧ variation r d = X ∧
      d.Q 0 2 = 0 ∧ d.Q 0 3 = 0 ∧ d.Q 1 2 = 0 ∧ ∀ i, d.Q i i = u i := by
  obtain ⟨v, hv⟩ := minor_surjective r (blocks X)
  refine ⟨lift v u δ, lift_symm v u δ, rfl, ?_, rfl, rfl, rfl, ?_⟩
  · rw [variation_lift, hv, hu, assemble_eq hX]
  · intro i
    fin_cases i <;> rfl

theorem variation_surjective (r : Root) (δ : ℝ) {X : Mat4} (hX : X.IsSymm) :
    ∃ d : Direction, d.Q.IsSymm ∧ d.ρ = δ ∧ variation r d = X :=
  let ⟨d, hd, hρ, hv, _⟩ := realize r δ hX (diagonal_right_inverse r (cross X))
  ⟨d, hd, hρ, hv⟩

theorem cross_sparse (r : Root) (d : Direction) (hs : d.Q.IsSymm) (h : Sparse d) :
    cross (variation r d) = 0 := by
  rw [variation, lowerVariation, (centered_symm r.point).eq, hs.eq, centered_eq]
  funext i
  fin_cases i <;>
    norm_num [cross, Root.point, RankOneKypJointVariation.commutator, scaledSkew,
      lowerProjector, mul_apply, vecMul, dotProduct, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, Fin.sum_univ_four, diagonal_apply, hs.apply 0 3, hs.apply 1 2, h.1, h.2.1, h.2.2]

theorem sparse_image (r : Root) (δ : ℝ) {X : Mat4} (hX : X.IsSymm) :
    (∃ d : Direction, d.Q.IsSymm ∧ d.ρ = δ ∧ variation r d = X ∧ Sparse d) ↔ cross X = 0 := by
  constructor
  · rintro ⟨d, hs, _, rfl, h⟩
    exact cross_sparse r d hs h
  · intro h
    have hu : diagonalImage r 0 = cross X := by
      rw [h]
      funext i
      fin_cases i <;> simp [diagonalImage]
    obtain ⟨d, hs, hρ, hv, _, h03, h12, hdiag⟩ := realize r δ hX hu
    exact ⟨d, hs, hρ, hv, hdiag, h03, h12⟩

end
end Mhd.RankOneKypStrictTangent
