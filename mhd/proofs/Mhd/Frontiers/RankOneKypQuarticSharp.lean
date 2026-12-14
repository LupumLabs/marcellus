import Mhd.Frontiers.RankOneKypQuarticAttainment
import Mhd.Frontiers.RankOneKypQuarticPerturb
import Mhd.Frontiers.RankOneKypQuarticStationary

/-! The intrinsic half-line problem has a unique positive minimizer. -/

namespace Mhd.RankOneKypQuartic

open RankOneKypCollisionBase

noncomputable section

variable (r : Root) {A B t : ℝ}

/-- Contact classification applies to every minimizer, including any putative tie. -/
theorem minimizer_square (r : Root) (hA : 0 < A) (hB : 0 < B) (ht : 0 < t) (hf : Feasible A B t)
    (hmin : ∀ a b u : ℝ, 0 < a → 0 < b → 0 < u → Feasible a b u → t ≤ u) :
    R₀ A B t = 0 ∧ R₁ A B t = 0 := by
  have hc := hmin _ _ _ (A₀_pos r) (β_pos r) (price_pos r) (benchmark_feasible r)
  have h₀ := hf.static_pos hA hB ht (by linarith only [hc, (price_bounds r).2])
  rcases contacts_or_stationary hA hB ht hf h₀ hmin with
    ⟨x, y, hx, hy, hne, dx, dy⟩ | ⟨x, hx, hz, ha, hb⟩
  · exact two_contacts_square ht.ne' hf hx hy hne dx dy
  · exact (no_stationary hB ht hf hx hz ha hb).elim

/-- Sharpness needs only the determinant on the closed frequency half-line. -/
theorem price_floor (hA : 0 < A) (hB : 0 < B) (ht : 0 < t) (hf : Feasible A B t) :
    T r ≤ t := by
  obtain ⟨a, b, u, ha, hb, hu, h, hmin⟩ := attainment r
  obtain ⟨h₀, h₁⟩ := minimizer_square r ha hb hu h hmin
  exact (square_price r ha hb hu h₀ h₁).1.trans (hmin A B t hA hB ht hf)

theorem sharp_iff (hA : 0 < A) (hB : 0 < B) (ht : 0 < t) :
    Feasible A B t ∧ t ≤ T r ↔ A = A₀ r ∧ B = β r ∧ t = T r := by
  constructor
  · rintro ⟨hf, hc⟩
    exact (square_iff r hA hB ht hc).mp (minimizer_square r hA hB ht hf
      fun _ _ _ ha hb hu h => hc.trans (price_floor r ha hb hu h))
  · rintro ⟨rfl,rfl,rfl⟩
    exact ⟨benchmark_feasible r, le_rfl⟩

end
end Mhd.RankOneKypQuartic
