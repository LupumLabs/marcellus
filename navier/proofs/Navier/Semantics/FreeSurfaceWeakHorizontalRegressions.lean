import Navier.Semantics.FreeSurfaceWeakHorizontalSeparation

/-! Focused regressions for the concrete extension, its seams, and arbitrary L2 separation. -/
namespace Navier.Semantics.FreeSurfaceWeakHorizontalRegressions
open Set MeasureTheory FreeSurfaceTriadGreen FreeSurfaceTriadTestClosure
open FreeSurfaceWeakPeriodic FreeSurfaceWeakHorizontalPeriodization
open FreeSurfaceWeakHorizontalSeparation
open scoped ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
noncomputable section

theorem extension_closed_square {χ : (ℝ × ℝ) → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hs : tsupport χ ⊆ Ioo 0 period ×ˢ Ioo 0 period) :
    ∃ χp : (ℝ × ℝ) → ℝ, ContDiff ℝ ∞ χp ∧
      (∀ x y, χp (x+period,y) = χp (x,y)) ∧
      (∀ x y, χp (x,y+period) = χp (x,y)) ∧ EqOn χp χ square := by
  obtain ⟨χp, hp, same⟩ := exists_periodic_extension hχ hc hs
  exact ⟨χp, hp.1, hp.2.1, hp.2.2, same⟩

/-- The periodized test agrees with the original on the upper corner, not just in the interior. -/
theorem extension_upper_corner {χ : (ℝ × ℝ) → ℝ} (hs : tsupport χ ⊆ interiorCell) :
    periodize χ (period, period) = χ (period, period) :=
  periodize_eqOn hs ⟨⟨period_pos.le, le_rfl⟩, ⟨period_pos.le, le_rfl⟩⟩

theorem seam_x_zero {χ : (ℝ × ℝ) → ℝ} (hs : tsupport χ ⊆ interiorCell)
    (y : ℝ) (hy : y ∈ Icc 0 period) :
    periodize χ (0,y) = 0 ∧ periodize χ (period,y) = 0 := by
  have atZero : χ (0,y) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    exact (lt_irrefl 0) (hs hmem).1.1
  have low := periodize_eqOn hs (show (0,y) ∈ square from ⟨⟨le_rfl, period_pos.le⟩, hy⟩)
  constructor
  · exact low.trans atZero
  · rw [show (period,y) = ((0:ℝ)+period,y) by simp, periodize_periodic_x]
    exact low.trans atZero

theorem seam_y_zero {χ : (ℝ × ℝ) → ℝ} (hs : tsupport χ ⊆ interiorCell)
    (x : ℝ) (hx : x ∈ Icc 0 period) :
    periodize χ (x,0) = 0 ∧ periodize χ (x,period) = 0 := by
  have atZero : χ (x,0) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    exact (lt_irrefl 0) (hs hmem).2.1
  have low := periodize_eqOn hs (show (x,0) ∈ square from ⟨hx, ⟨le_rfl, period_pos.le⟩⟩)
  constructor
  · exact low.trans atZero
  · rw [show (x,period) = (x,(0:ℝ)+period) by simp, periodize_periodic_y]
    exact low.trans atZero

theorem negative_shift (χ : (ℝ × ℝ) → ℝ) (x y : ℝ) :
    periodize χ (x-period,y-period) = periodize χ (x,y) := by
  have first := periodize_periodic_x χ (x-period) (y-period)
  have second := periodize_periodic_y χ x (y-period)
  simp only [sub_add_cancel] at first second
  exact first.symm.trans second.symm

theorem zero_extension : periodize (fun _ : ℝ × ℝ => (0 : ℝ)) = 0 := by
  funext x
  exact finsum_zero

theorem empty_support_extension {χ : (ℝ × ℝ) → ℝ} (hs : tsupport χ = ∅) :
    periodize χ = 0 := by
  have hχ : χ = 0 := by
    funext x
    apply image_eq_zero_of_notMem_tsupport
    rw [hs]
    exact notMem_empty x
  rw [hχ]
  exact zero_extension

theorem separates_zero_iff (f : TopL2) : f = 0 ↔
    ∀ (χ : (ℝ × ℝ) → ℝ) (hχ : IsHorizontalTest χ),
      inner ℝ (horizontalL2 χ hχ.1.continuous) f = 0 := by
  constructor
  · intro hf χ hχ
    rw [hf, inner_zero_right]
  · exact horizontalL2_separates f

theorem arbitrary_L2_pairing_ext (f g : TopL2)
    (h : ∀ (χ : (ℝ × ℝ) → ℝ) (hχ : IsHorizontalTest χ),
      inner ℝ (horizontalL2 χ hχ.1.continuous) f =
        inner ℝ (horizontalL2 χ hχ.1.continuous) g) : f = g :=
  horizontalL2_ext f g h

end
end Navier.Semantics.FreeSurfaceWeakHorizontalRegressions
