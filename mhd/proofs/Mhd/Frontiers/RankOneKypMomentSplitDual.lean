import Mhd.Frontiers.RankOneKypMomentSplitWeights

/-! Weak duality for the repaired residual on the nine tests. -/

namespace Mhd.RankOneKypMomentRigidity.Moments

open scoped RealInnerProductSpace MatrixOrder

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (s : Moments E) (w : SplitSeed) (β ρ t : ℝ)

/-- Split the Schur multipliers between the two endpoints. -/
def splitSchur : ℝ :=
  (w.lower14 t).pair (Split.schur (s.L14 β 1) β) +
  (w.lower23 t).pair (Split.schur (s.L23 β 1 t) β) +
  Split.V₁.pair (Split.schur (s.L14 β ρ) β) +
  Split.V₂.pair (Split.schur (s.L23 β ρ t) β)

/-- The Y factor stays inside the expectation. -/
def splitY : ℝ :=
  Split.Q₁l.pair (Split.compressedY s (s.L14 β 1) w.x₁ w.y) +
  Split.Q₂l.pair (Split.compressedY s (s.L23 β 1 t) w.x₂ w.y) +
  Split.Q₁u.pair (Split.compressedY s (s.L14 β ρ) w.x₁ w.y) +
  Split.Q₂u.pair (Split.compressedY s (s.L23 β ρ t) w.x₂ w.y)

/-- Both products use the lower mixed tensor. -/
def splitMixed : ℝ :=
  3 * ⟪compress (s.L14 β 1) 0 1 w.x₁, compress (s.L23 β 1 t) 0 1 w.x₂⟫ +
  ⟪compress (s.L14 β 1) 1 1 w.y, compress (s.L23 β 1 t) 1 1 w.y⟫ / 4

def psi : ℝ :=
  s.splitSchur w β ρ t + s.splitY w β ρ t + Split.plane (s.L14 β ρ) / 4 +
  Split.plane (s.L23 β 1 t) + s.splitMixed w β t

def residual : ℝ :=
  w.α₁ t * s.g₁ t + w.α₂ t * s.g₂ t - s.psi w β ρ t

variable {s w β ρ t} {ε : ℝ}

theorem Nine.schur_le (h : s.Nine β ρ t) (hb : 0 < β) (hw : w.Valid t ε) :
    ε * s.tau β t ≤ s.splitSchur w β ρ t := by
  rw [← Split.trace_sum s hb 1 t, mul_add]
  exact (add_le_add (hw.left.pay (Split.schur_psd h.lower.left hb))
    (hw.right.pay (Split.schur_psd h.lower.right hb))).trans
    ((le_add_of_nonneg_right (Split.V₁_psd.pair_nonneg (Split.schur_psd h.upper14 hb))).trans
      (le_add_of_nonneg_right (Split.V₂_psd.pair_nonneg (Split.schur_psd h.upper23 hb))))

theorem Nine.y_nonneg (h : s.Nine β ρ t) (w : SplitSeed) : 0 ≤ s.splitY w β ρ t :=
  add_nonneg (add_nonneg (add_nonneg
    (Split.Q₁l_psd.pair_nonneg (Split.compressedY_psd h.y14 _ _))
    (Split.Q₂l_psd.pair_nonneg (Split.compressedY_psd h.y23 _ _)))
    (Split.Q₁u_psd.pair_nonneg (Split.compressedY_psd h.y14u _ _)))
    (Split.Q₂u_psd.pair_nonneg (Split.compressedY_psd h.y23u _ _))

theorem Tests.mixed_nonneg (h : s.Tests β 1 t) (w : SplitSeed) : 0 ≤ s.splitMixed w β t :=
  add_nonneg (mul_nonneg (by norm_num) (cross h.mixed 0 0 1 w.x₁ w.x₂))
    (div_nonneg (cross h.mixed 1 1 1 w.y w.y) (by norm_num))

theorem Nine.psi_le (h : s.Nine β ρ t) (hb : 0 < β) (hw : w.Valid t ε) :
    ε * s.tau β t ≤ s.psi w β ρ t := by
  apply le_add_of_le_of_nonneg _ (h.lower.mixed_nonneg w)
  apply le_add_of_le_of_nonneg _ (Split.plane_nonneg h.lower.right)
  apply le_add_of_le_of_nonneg _ (div_nonneg (Split.plane_nonneg h.upper14) (by norm_num))
  exact le_add_of_le_of_nonneg (h.schur_le hb hw) (h.y_nonneg w)

/-- The two one-sided signs suffice. No bound on means or covariance is needed. -/
theorem Nine.residual_le (h : s.Nine β ρ t) (hb : 0 < β) (hw : w.Valid t ε) :
    s.residual w β ρ t ≤ -(ε * s.tau β t) := by
  have hg := add_nonpos (mul_nonpos_of_nonneg_of_nonpos hw.first h.first)
    (mul_nonpos_of_nonpos_of_nonneg hw.second h.second)
  simpa only [residual, zero_sub] using sub_le_sub hg (h.psi_le hb hw)

end
end Mhd.RankOneKypMomentRigidity.Moments
