import Max.Hypotheses.PolyMax.Annulus.Fractional.Sparse

/-! # Logarithmic scale on the deep and ordinary edges -/

namespace Max.Hypotheses.PolyMax.Annulus.Fractional

open Filter Topology
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

open Finset Path

variable {m k : ℕ} {b B D : ℝ} {r : Fin m → ℂ}

/-- The full dynamic range is paid only for edges incident to deep labels. -/
theorem variation_le (hb : 0 < b) (le : b ≤ B) (wide : 1 ≤ D)
    (nz : ∀ i, r i ≠ 0) (hi : ∀ i, ‖r i‖^2 ≤ B)
    (spread : ∀ i j, ‖r i‖^2 ≤ D * ‖r j‖^2)
    (small : (Finset.univ.filter fun i => ‖r i‖^2 ≤ b).card ≤ 3)
    (levels : Levels (fun i => ‖r i‖^2) k) :
    variation r ≤ k * Real.log (B/b) + 6*Real.log D := by
  have pos (i) := pow_pos (norm_pos_iff.mpr (nz i)) 2
  have pair (i j) :
      Real.log (‖r i/r j‖^2) = Real.log (‖r i‖^2) - Real.log (‖r j‖^2) := by
    rw [norm_div,div_pow,Real.log_div (pos i).ne' (pos j).ne']
  have diff (i j) : Real.log (‖r i‖^2) - Real.log (‖r j‖^2) ≤ Real.log D := by
    rw [← Real.log_div (pos i).ne' (pos j).ne']
    exact Real.log_le_log (div_pos (pos i) (pos j)) ((div_le_iff₀ (pos j)).mpr (spread i j))
  have total := (levels.floor b).sum hb le (fun i => le_max_left ..)
    (fun i => max_le le (hi i))
  unfold variation
  simp_rw [pair]
  refine le_trans ?_ (add_le_add_left total _)
  refine except_three _ small (Real.log_nonneg wide) (fun _ => abs_nonneg _)
    (fun _ => abs_sub_le_iff.mpr ⟨diff _ _,diff _ _⟩) ?_
  intro i a c
  simp only [mem_filter,Finset.mem_univ,true_and,not_le] at a c
  rw [max_eq_right a.le,max_eq_right c.le]

end
end Max.Hypotheses.PolyMax.Annulus.Fractional
