import Mhd.Frontiers.RankOneKypSparsePremiumBlocks

/-! Exact prices for the pure pencil and an exact reduction in every direction.
The change of coordinates is invertible and preserves all attainable costs
after the affine shift. No closure of a feasible set is required. -/

namespace Mhd.RankOneKypSparsePremium

open RankOneKypStrictTangent (multiplier driftAt penalty penalty_psd)

open Matrix RankOneKypCollisionBase RankOneKypRecoveryBounds

noncomputable section

/-- The invariant in the original variables, with the two principal blocks of L
and only the upper-right block of R. -/
def premium (r : Root) : ℝ :=
  let L := multiplier r
  let A := L.submatrix left left
  let B := L.submatrix right right
  let K := off (penalty r)
  2 * Real.sqrt (trace (A * K * B * Kᵀ) +
    2 * Real.sqrt (A.det * B.det) * |K.det|)

def baseCost (r : Root) (d e n : ℝ) : ℝ :=
  e * trace (multiplier r * penalty r) + n * trace (multiplier r) - 96*r.W^2*d

/-- The residual after subtracting the common shift and taking the congruence. -/
def transform (G X : Mat4) : Mat4 := Gᵀ * X * G

/-- The reduced problem in (0,3 | 1,2) order, still indexed in physical coordinates.
The off-block condition leaves precisely the two symmetric diagonal blocks free. -/
def reducedCosts (C : Mat2) (D : Mat4) (d e : ℝ) : Set ℝ :=
  {z | ∃ Y : Mat4, Y.PosSemidef ∧ (Y + d • D).PosSemidef ∧
    off Y = -(e • C) ∧ trace Y = z}

private theorem transform_add (G X Y : Mat4) :
    transform G (X + Y) = transform G X + transform G Y := by
  simp only [transform, Matrix.mul_add, Matrix.add_mul]

private theorem transform_smul (G X : Mat4) (d : ℝ) :
    transform G (d • X) = d • transform G X := by
  simp only [transform, Matrix.mul_smul, Matrix.smul_mul]

private theorem transform_inv {G H : Mat4} (h : G * H = 1) (X : Mat4) :
    transform H (transform G X) = X := by
  have ht : Hᵀ * Gᵀ = 1 := by rw [← transpose_mul, h, transpose_one]
  simp only [transform, ← Matrix.mul_assoc, ht, Matrix.one_mul, Matrix.mul_assoc X, h,
    Matrix.mul_one]

private theorem transform_psd (G : Mat4) {X : Mat4} (h : X.PosSemidef) :
    (transform G X).PosSemidef := by
  simpa only [transform, conjTranspose_eq_transpose_of_trivial] using
    h.conjTranspose_mul_mul_same G

private theorem off_transform (A B : Mat2) (X : Mat4) :
    off (transform (diagBlocks A B) X) = Aᵀ * off X * B := off_congruence A B X

private theorem transform_trace {r : Root} {G : Mat4} (hg : multiplier r = G * Gᵀ)
    (X : Mat4) (d e n : ℝ) :
    trace (transform G (X - (e • penalty r + n • 1))) =
      trace (multiplier r * X) - 96*r.W^2*d - baseCost r d e n := by
  rw [transform, trace_mul_cycle, ← hg, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul,
    Matrix.mul_smul, Matrix.mul_one, trace_sub, trace_add, trace_smul, trace_smul]
  simp only [smul_eq_mul, baseCost]
  ring

/-- Equivalence of attainable costs before and after whitening, for arbitrary d,e,n. -/
theorem tangent_iff_reduced {r : Root} {A B : Mat2} (ha : IsUnit A.det) (hb : IsUnit B.det)
    (hL : multiplier r = diagBlocks A B * (diagBlocks A B)ᵀ) (d e n z : ℝ) :
    z ∈ tangentCosts r d e n ↔ z - baseCost r d e n ∈
      reducedCosts (Aᵀ * off (penalty r) * B) (transform (diagBlocks A B) (driftAt r)) d e := by
  let G := diagBlocks A B
  let H := diagBlocks A⁻¹ B⁻¹
  let E := e • penalty r + n • (1 : Mat4)
  have hGH : G * H = 1 := by
    rw [show G * H = _ from diagBlocks_mul A B A⁻¹ B⁻¹,
      mul_nonsing_inv _ ha, mul_nonsing_inv _ hb, diagBlocks_one]
  have hHG : H * G = 1 := by
    rw [show H * G = _ from diagBlocks_mul A⁻¹ B⁻¹ A B,
      nonsing_inv_mul _ ha, nonsing_inv_mul _ hb, diagBlocks_one]
  have hE : off (transform G E) = e • (Aᵀ * off (penalty r) * B) := by
    simp only [G, E, off_transform, off_add, off_smul, off_one, smul_zero, add_zero,
      Matrix.mul_smul, Matrix.smul_mul]
  constructor
  · rintro ⟨X,hX,h₁,h₂,rfl⟩
    refine ⟨transform G (X-E), transform_psd G h₁, ?_, ?_, transform_trace hL X d e n⟩
    · rw [← transform_smul, ← transform_add, sub_add_eq_add_sub]
      exact transform_psd G h₂
    · have h₀ := ((range_iff X).mp hX).2
      simp only [G, E, off_transform, off_sub, h₀, off_add, off_smul, off_one, smul_zero,
        add_zero, zero_sub, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul]
  rintro ⟨Y,hY,h₂,hC,hz⟩
  let X := transform H Y + E
  have hX : X - E = transform H Y := add_sub_cancel_right _ _
  have ht : transform G (X-E) = Y := by rw [hX, transform_inv hHG]
  refine ⟨X, (range_iff X).mpr ⟨?_,?_⟩, ?_, ?_, ?_⟩
  · have hs := isHermitian_iff_isSymm.mp (transform_psd H hY).isHermitian
    have hp := isHermitian_iff_isSymm.mp (penalty_psd r).isHermitian
    exact hs.add ((hp.smul e).add (isSymm_one.smul n))
  · have h₀ : off (transform G X) = 0 := by
      rw [show X = transform H Y + E from rfl, transform_add, transform_inv hHG, off_add,
        hC, hE, neg_add_cancel]
    rw [← transform_inv hGH X, off_transform A⁻¹ B⁻¹, h₀,
      Matrix.mul_zero, Matrix.zero_mul]
  · change (X-E).PosSemidef
    rw [hX]
    exact transform_psd H hY
  · change (X + d • driftAt r - E).PosSemidef
    have h := transform_psd H h₂
    rw [transform_add, transform_smul, transform_inv hGH] at h
    rw [← sub_add_eq_add_sub, hX]
    exact h
  · have h := transform_trace hL X d e n
    change trace (transform G (X-E)) = _ at h
    rw [ht, hz] at h
    exact (sub_left_inj.mp h).symm

private theorem reduced_zero (C : Mat2) (D : Mat4) (e : ℝ) :
    reducedCosts C D 0 e = completionCosts C e := by
  ext z
  rw [completion_iff]
  simp [reducedCosts]

/-- For pure pencil perturbations this is an attained minimum in the original
six-variable problem. The Euclidean margin is shifted before whitening. -/
theorem pure_pencil_minimum (r : Root) {e : ℝ} (he : 0 ≤ e) (n : ℝ) :
    IsLeast (tangentCosts r 0 e n)
      (e * (trace (multiplier r * penalty r) + premium r) + n * trace (multiplier r)) := by
  obtain ⟨A,B,hA,hB,ha,hb,hL⟩ := multiplier_factors r
  let C := Aᵀ * off (penalty r) * B
  have hp : premium r = 2 * nuclear C := by
    simp only [premium, C, nuclear_congruence, hA, hB]
  have hcost (z : ℝ) : z ∈ tangentCosts r 0 e n ↔
      z - baseCost r 0 e n ∈ completionCosts C e := by
    rw [tangent_iff_reduced ha hb hL, reduced_zero]
  have h := completion_minimum C he
  rw [hp]
  constructor
  · rw [hcost, show e * (trace (multiplier r * penalty r) + 2*nuclear C) +
        n*trace (multiplier r) - baseCost r 0 e n = 2*e*nuclear C by unfold baseCost; ring]
    exact h.1
  intro z hz
  have hz' := h.2 ((hcost z).mp hz)
  unfold baseCost at hz'
  linarith only [hz']

theorem pure_pencil_price (r : Root) {e : ℝ} (he : 0 ≤ e) (n : ℝ) :
    price r 0 e n =
      e * (trace (multiplier r * penalty r) + premium r) + n * trace (multiplier r) :=
  (pure_pencil_minimum r he n).csInf_eq

end
end Mhd.RankOneKypSparsePremium
