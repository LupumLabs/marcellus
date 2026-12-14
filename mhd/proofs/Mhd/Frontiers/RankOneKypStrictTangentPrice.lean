import Mhd.Frontiers.RankOneKypStrictTangent
import Mhd.Frontiers.RankOneKypStrictTangentSpectral

/-! The full closed tangent problem at the exact collision.
One fixed combination of diagonal entries suffices for all nonnegative opening
speeds and all pencil and margin specifications. -/

namespace Mhd.RankOneKypStrictTangent

open Matrix RankOneKypCollisionBase RankOneKypLowerCertificates RankOneKypRecoveryBounds
open RankOneKypJointDual RankOneKypJointVariation RankOneKypPerspective RankOneKypTraceGap
open scoped MatrixOrder

noncomputable section

def demand (r : Root) (η m : ℝ) : Mat4 := η • penalty r + m • 1

theorem demand_symm (r : Root) (η m : ℝ) : (demand r η m).IsSymm :=
  ((isHermitian_iff_isSymm.mp (penalty_psd r).isHermitian).smul η).add (isSymm_one.smul m)

/-- The two endpoint conditions share the same design perturbation. -/
structure Feasible (r : Root) (δ η m : ℝ) (d : Direction) : Prop where
  symm : d.Q.IsSymm
  ratio : d.ρ = δ
  lower : (variation r d - demand r η m).PosSemidef
  upper : (upperVariation (centered r.point) r.A r.B r.W d - demand r η m).PosSemidef

theorem Feasible.shifted {r : Root} {δ η m : ℝ} {d : Direction}
    (h : Feasible r δ η m d) :
    (variation r d - demand r η m + δ • driftAt r).PosSemidef := by
  have hu := h.upper
  rw [upperVariation, h.ratio, add_sub_right_comm] at hu
  exact hu

def spectrum (r : Root) : Spectral (multiplier r) (driftAt r) :=
  (Spectral.exists_basis (multiplier_pos r) (drift_symm r)).some

def alpha (r : Root) : ℝ := (spectrum r).value - 96 * r.W ^ 2

def beta (r : Root) : ℝ := trace (multiplier r * penalty r)

def gamma (r : Root) : ℝ := trace (multiplier r)

def price (r : Root) (δ η m : ℝ) : ℝ := alpha r * δ + beta r * η + gamma r * m

def target (r : Root) (δ η m : ℝ) : Mat4 := demand r η m + δ • (spectrum r).correction

theorem target_symm (r : Root) (δ η m : ℝ) : (target r δ η m).IsSymm :=
  (demand_symm r η m).add ((isHermitian_iff_isSymm.mp
    (spectrum r).correction_psd.isHermitian).smul δ)

theorem target_feasible (r : Root) {δ : ℝ} (hδ : 0 ≤ δ) (η m : ℝ) {d : Direction}
    (hs : d.Q.IsSymm) (hρ : d.ρ = δ) (hv : variation r d = target r δ η m) :
    Feasible r δ η m d := by
  refine ⟨hs, hρ, ?_, ?_⟩
  · rw [hv, target, add_sub_cancel_left]
    exact (spectrum r).correction_psd.smul hδ
  · rw [upperVariation, hρ, add_sub_right_comm]
    change (variation r d - demand r η m + δ • driftAt r).PosSemidef
    rw [hv, target, add_sub_cancel_left, ← smul_add]
    exact (spectrum r).shifted_psd.smul hδ

theorem cost_gap (r : Root) (δ η m : ℝ) {d : Direction} (hs : d.Q.IsSymm) (hρ : d.ρ = δ) :
    cost r d - price r δ η m =
      trace (multiplier r * (variation r d - demand r η m)) - δ * (spectrum r).value := by
  simp only [cost, normalizedCostVariation, hρ, price, alpha, beta, gamma, demand,
    Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, trace_sub, trace_add,
    trace_smul, smul_eq_mul, stationarity r d hs]
  ring

theorem price_lower {r : Root} {δ η m : ℝ} (hδ : 0 ≤ δ) {d : Direction}
    (h : Feasible r δ η m d) : price r δ η m ≤ cost r d := by
  rw [← sub_nonneg, cost_gap r δ η m h.symm h.ratio]
  exact sub_nonneg.mpr ((spectrum r).lower hδ h.lower h.shifted)

theorem price_eq_iff {r : Root} {δ η m : ℝ} (hδ : 0 ≤ δ) {d : Direction}
    (h : Feasible r δ η m d) :
    cost r d = price r δ η m ↔ variation r d = target r δ η m := by
  rw [← sub_eq_zero, cost_gap r δ η m h.symm h.ratio, sub_eq_zero, target,
    add_comm, ← sub_eq_iff_eq_add]
  constructor
  · exact fun he => (spectrum r).unique hδ h.lower h.shifted he.symm
  · intro he
    rw [he, Matrix.mul_smul, trace_smul, (spectrum r).price, smul_eq_mul]

private def flip : Mat4 := diagonal ![1, -1, -1, 1]

private theorem flip_drift (r : Root) : flip * driftAt r * flipᴴ = driftAt r := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [flip, driftAt, ratioVariation, RankOneKypJointVariation.commutator, centered_eq,
      scaledSkew, cons_val_two, cons_val_three, mul_apply, Fin.sum_univ_four]

private theorem flip_trace (r : Root) (X : Mat4) :
    trace (multiplier r * (flip * X * flipᴴ)) = trace (multiplier r * X) := by
  rw [multiplier, trace_blockWeight, trace_blockWeight]
  simp [flip, cons_val_two, cons_val_three]

/-- Uniqueness forces invariance under the block sign flip. -/
theorem correction_block (r : Root) : cross (spectrum r).correction = 0 := by
  let s := spectrum r
  have hl := s.correction_psd.mul_mul_conjTranspose_same flip
  have hu := s.shifted_psd.mul_mul_conjTranspose_same flip
  rw [Matrix.mul_add, Matrix.add_mul, flip_drift] at hu
  have he : flip * s.correction * flipᴴ = s.correction := by
    simpa only [one_smul] using s.unique (show (0 : ℝ) ≤ 1 by norm_num) hl
      (by rw [one_smul]; exact hu)
      (by rw [one_mul, flip_trace, s.price])
  change cross s.correction = 0
  funext i
  have hh := congrFun (congrArg cross he) i
  fin_cases i <;> simp [cross, flip, cons_val_two, cons_val_three] at hh ⊢ <;> linarith

def mode (r : Root) : Fin 4 → ℝ := diagonalLift r (cross (penalty r))

theorem target_cross (r : Root) (δ η m : ℝ) :
    diagonalImage r (η • mode r) = cross (target r δ η m) := by
  have h := correction_block r
  have hg := diagonal_right_inverse r (cross (penalty r))
  change diagonalImage r (mode r) = _ at hg
  have hsc : diagonalImage r (η • mode r) = η • diagonalImage r (mode r) := by
    funext i
    fin_cases i <;> simp [diagonalImage, cons_val_two, cons_val_three] <;> ring
  rw [hsc, hg]
  funext i
  have hi := congrFun h i
  fin_cases i <;> simp [cross, target, demand, cons_val_two, cons_val_three] at hi ⊢ <;> simp [hi]

/-- A single fixed fifth storage mode attains the unrestricted minimum on every ray.
In fact the z perturbation is also zero in this realization. -/
theorem attain (r : Root) {δ : ℝ} (hδ : 0 ≤ δ) (η m : ℝ) :
    ∃ d : Direction, Feasible r δ η m d ∧ cost r d = price r δ η m ∧
      Extended (mode r) d ∧ d.Q 0 2 = 0 ∧ ∀ i, d.Q i i = η * mode r i := by
  obtain ⟨d, hs, hρ, hv, h02, h03, h12, hi⟩ :=
    realize r δ (target_symm r δ η m) (target_cross r δ η m)
  have hf := target_feasible r hδ η m hs hρ hv
  exact ⟨d, hf, (price_eq_iff hδ hf).mpr hv, ⟨h03, h12, η, hi⟩, h02, hi⟩

theorem full_minimum (r : Root) {δ : ℝ} (hδ : 0 ≤ δ) (η m : ℝ) :
    IsLeast {j : ℝ | ∃ d, Feasible r δ η m d ∧ cost r d = j} (price r δ η m) := by
  obtain ⟨d, hf, hc, _⟩ := attain r hδ η m
  refine ⟨⟨d, hf, hc⟩, ?_⟩
  rintro _ ⟨e, he, rfl⟩
  exact price_lower hδ he

end
end Mhd.RankOneKypStrictTangent
