import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.WindowSample
import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.WindowSolve

/-! # An invertible base point and a limitation of affine offsets

The two rays impose eight independent rows even when the first two weights
are fixed. With the final coefficient set to zero, those rows force a negative
quadratic form already at k = 4/5 as soon as the first diagonal is positive.
This rules out that particular affine matrix test.
The quadratic offset gives a full open neighborhood of certificates.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.WindowRank

open WindowBlock WindowSample WindowSolve WindowLocal Filter Topology

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

variable {W : Data}

private theorem zero (a : Hit W first) (b : Hit W second) (hm : W 0 = 0) (hn : W 1 = 0) :
    W = 0 := by
  have h₀ := congrFun a 0
  have h₁ := congrFun a 1
  have h₂ := congrFun a 2
  have h₃ := congrFun a 3
  have h₄ := congrFun b 0
  have h₅ := congrFun b 1
  have h₆ := congrFun b 2
  have h₇ := congrFun b 3
  simp [rows] at h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇
  norm_num [first, second, matrix, slope, offset, height, Schur.form, hm, hn]
    at h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇
  ext i
  fin_cases i
  · exact hm
  · exact hn
  all_goals simp only [Pi.zero_apply]
  all_goals linarith! only [h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇]

/-- The ten scalar equations give a unique solution at the base pair. -/
theorem injective : Function.Injective (system pair) := by
  rw [injective_iff_map_eq_zero]
  intro U h
  have a : Hit U first := by
    ext i
    fin_cases i
    exacts [congrFun h 2, congrFun h 3, congrFun h 4, congrFun h 5]
  have b : Hit U second := by
    ext i
    fin_cases i
    exacts [congrFun h 6, congrFun h 7, congrFun h 8, congrFun h 9]
  exact zero a b (congrFun h 0) (congrFun h 1)

/-- A concrete obstruction if one drops the quadratic term of the multiplier. -/
theorem affine_obstruction (a : Hit W first) (b : Hit W second) (lead : 0 < W 2)
    (flat : W 9 = 0) : Schur.form (matrix W (4 / 5)) 1 (-3) 7 < 0 := by
  have h₀ := congrFun a 0
  have h₁ := congrFun a 1
  have h₂ := congrFun a 2
  have h₃ := congrFun a 3
  have h₄ := congrFun b 0
  have h₅ := congrFun b 1
  have h₆ := congrFun b 2
  have h₇ := congrFun b 3
  simp [rows] at h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇
  norm_num [first, second, matrix, slope, offset, height, Schur.form, flat]
    at h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇ ⊢
  linarith only [lead, h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇]

theorem quadratic_required (r : Ready W pair) : W 9 ≠ 0 := by
  intro flat
  have mem : (4 / 5 : ℝ) ∈ Set.Icc (-1) 1 := by constructor <;> norm_num
  exact (affine_obstruction r.first r.second r.lead flat).not_ge
    (Schur.form_nonneg (r.good _ mem) (r.sign _ mem) _ _ _)

/-- Nonempty open regime with exact simultaneous interpolation. -/
theorem near : ∀ᶠ p in 𝓝 pair, Ready (solve data p) p := by
  have h := WindowSolve.near data injective
  refine neighborhood (WindowSolve.continuous data injective) continuousAt_id ?_
    (h.mono fun _ w => w.1) (h.mono fun _ w => w.2)
  rw [initial injective hit₁ hit₂]
  exact stable

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.WindowRank
