import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.CubicGap.Existence

/-! The fixed cubic panel obstruction. The straight diagonal path meets every
premise of `fixed_cubic_obstruction` with one panel, so the premises are consistent. -/

open MeasureTheory Set

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.CubicGap.Control

noncomputable section

/-- One panel `[0, 1]`. -/
def unitSeams : Seams 1 where
  knot i := i
  start := Nat.cast_zero
  ordered _ _ _ _ h := Nat.cast_le.mpr h

/-- The diagonal `x₁ = x₂ = t` is an admissible one-panel cubic competitor. Its action
`∫₀¹ g` exceeds `A*` by at least the cubic gap. -/
theorem diagonal_line_pays :
    2 * ((∫ σ in (0 : ℝ)..1 / 2, √(metric σ)) ^ 2 + (∫ σ in (1 / 2 : ℝ)..1, √(metric σ)) ^ 2) +
        1 / 2551500000 ≤ ∫ t in (0 : ℝ)..1, metric t := by
  have ac : AbsolutelyContinuousOnInterval (fun t : ℝ => t) 0 1 :=
    (LipschitzWith.id.lipschitzOnWith (s := uIcc 0 1)).absolutelyContinuousOnInterval
  have line : (fun t : ℝ => (lagrangian t (deriv (fun t : ℝ => t) t) +
      lagrangian t (deriv (fun t : ℝ => t) t)) / 2) = metric := by
    funext t
    simp [lagrangian]
  have cubic : CubicOn unitSeams fun t : ℝ => t := fun i hi =>
    ⟨Polynomial.X, Polynomial.natDegree_X_le.trans (by norm_num), fun t _ => by simp⟩
  have finite : IntervalIntegrable metric volume 0 1 := by
    refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one ?_
    refine continuousOn_const.add (continuousOn_const.div (continuousOn_const.add continuousOn_id)
      fun t ht => ?_)
    linarith [ht.1]
  have h := fixed_cubic_obstruction ac ac (fun t ht => ⟨ht.1, ht.1⟩) ⟨rfl, rfl⟩ (by norm_num)
    ⟨rfl, rfl⟩ (line ▸ finite) unitSeams (by norm_num [unitSeams]) cubic cubic
  rw [line] at h
  simpa using h

end

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.CubicGap.Control
