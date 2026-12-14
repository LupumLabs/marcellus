import Navier.Semantics.FreeSurfaceWeakPeriodic
import Mathlib.Algebra.BigOperators.Finprod

/-! Smooth horizontal extensions by a locally finite sum of integer translates.
Only the concrete two-dimensional physical cell is used. -/
namespace Navier.Semantics.FreeSurfaceWeakHorizontalPeriodization
open Set MeasureTheory FreeSurfaceTriadGreen FreeSurfaceTriadTestClosure
open FreeSurfaceWeakPeriodic
open scoped Topology ContDiff BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
noncomputable section

def interiorCell : Set (ℝ × ℝ) := Ioo 0 period ×ˢ Ioo 0 period

def translate (k : ℤ × ℤ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (x.1 + (k.1 : ℝ) * period, x.2 + (k.2 : ℝ) * period)

def periodize (χ : (ℝ × ℝ) → ℝ) (x : ℝ × ℝ) : ℝ :=
  ∑ᶠ k : ℤ × ℤ, χ (translate k x)

private theorem finite_int_mul_window (a b : ℝ) :
    {m : ℤ | a < (m : ℝ) * period ∧ (m : ℝ) * period < b}.Finite := by
  obtain ⟨l, hl⟩ := exists_int_lt (a / period)
  obtain ⟨u, hu⟩ := exists_int_gt (b / period)
  refine (finite_Icc l u).subset ?_
  intro m hm
  have lower : (l : ℝ) < (m : ℝ) :=
    hl.trans ((div_lt_iff₀ period_pos).mpr hm.1)
  have upper : (m : ℝ) < (u : ℝ) :=
    ((lt_div_iff₀ period_pos).mpr hm.2).trans hu
  exact ⟨by exact_mod_cast lower.le, by exact_mod_cast upper.le⟩

/-- A single finite translate window works throughout a neighbourhood. -/
private theorem local_window {χ : (ℝ × ℝ) → ℝ}
    (hχ : tsupport χ ⊆ interiorCell) (x : ℝ × ℝ) :
    ∃ s : Finset (ℤ × ℤ), ∀ᶠ y in 𝓝 x,
      Function.support (fun k => χ (translate k y)) ⊆ s := by
  let A : Set ℤ := {m | -x.1 - 1 < (m : ℝ) * period ∧
    (m : ℝ) * period < period - x.1 + 1}
  let B : Set ℤ := {m | -x.2 - 1 < (m : ℝ) * period ∧
    (m : ℝ) * period < period - x.2 + 1}
  have hA : A.Finite := finite_int_mul_window _ _
  have hB : B.Finite := finite_int_mul_window _ _
  refine ⟨(hA.prod hB).toFinset, ?_⟩
  have nhds : Ioo (x.1-1) (x.1+1) ×ˢ Ioo (x.2-1) (x.2+1) ∈ 𝓝 x :=
    (isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨⟨by linarith, by linarith⟩,
      ⟨by linarith, by linarith⟩⟩
  filter_upwards [nhds] with y hy
  intro k hk
  have inside := hχ (subset_tsupport χ hk)
  change (0 < y.1 + (k.1 : ℝ)*period ∧ y.1 + (k.1 : ℝ)*period < period) ∧
    (0 < y.2 + (k.2 : ℝ)*period ∧ y.2 + (k.2 : ℝ)*period < period) at inside
  apply (hA.prod hB).mem_toFinset.mpr
  exact ⟨⟨by linarith [hy.1.2, inside.1.1],
    by linarith [hy.1.1, inside.1.2]⟩,
    ⟨by linarith [hy.2.2, inside.2.1],
    by linarith [hy.2.1, inside.2.2]⟩⟩

theorem periodize_contDiff {χ : (ℝ × ℝ) → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hs : tsupport χ ⊆ interiorCell) : ContDiff ℝ ∞ (periodize χ) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  obtain ⟨s, hs⟩ := local_window hs x
  have smooth (k : ℤ × ℤ) : ContDiff ℝ ∞ (fun y => χ (translate k y)) :=
    hχ.comp ((contDiff_fst.add contDiff_const).prodMk
      (contDiff_snd.add contDiff_const))
  refine (ContDiffAt.sum (s := s) (fun k _ => (smooth k).contDiffAt)).congr_of_eventuallyEq ?_
  filter_upwards [hs] with y hy
  exact finsum_eq_sum_of_support_subset _ hy

theorem periodize_periodic_x (χ : (ℝ × ℝ) → ℝ) (x y : ℝ) :
    periodize χ (x + period, y) = periodize χ (x, y) := by
  apply finsum_eq_of_bijective (fun k : ℤ × ℤ => (k.1 + 1, k.2))
  · constructor
    · intro a b hab
      apply Prod.ext
      · have := congrArg Prod.fst hab
        simpa using this
      · simpa only using congrArg (fun k : ℤ × ℤ => k.2) hab
    · intro k
      exact ⟨(k.1 - 1, k.2), by ext <;> simp⟩
  · intro k
    congr 1
    apply Prod.ext
    · dsimp [translate]
      push_cast
      ring
    · rfl

theorem periodize_periodic_y (χ : (ℝ × ℝ) → ℝ) (x y : ℝ) :
    periodize χ (x, y + period) = periodize χ (x, y) := by
  apply finsum_eq_of_bijective (fun k : ℤ × ℤ => (k.1, k.2 + 1))
  · constructor
    · intro a b hab
      apply Prod.ext
      · simpa only using congrArg (fun k : ℤ × ℤ => k.1) hab
      · have := congrArg Prod.snd hab
        simpa using this
    · intro k
      exact ⟨(k.1, k.2 - 1), by ext <;> simp⟩
  · intro k
    congr 1
    apply Prod.ext
    · rfl
    · dsimp [translate]
      push_cast
      ring

private theorem int_translate_eq_zero {x : ℝ} {m : ℤ} (hx : x ∈ Icc 0 period)
    (hm : 0 < x + (m : ℝ) * period ∧ x + (m : ℝ) * period < period) : m = 0 := by
  by_contra h
  rcases (lt_or_gt_of_ne h) with hneg | hpos
  · have hm' : (m : ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
    have := mul_le_mul_of_nonneg_right hm' period_pos.le
    linarith [hx.2, hm.1]
  · have hm' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
    have := mul_le_mul_of_nonneg_right hm' period_pos.le
    linarith [hx.1, hm.2]

theorem periodize_eqOn {χ : (ℝ × ℝ) → ℝ} (hs : tsupport χ ⊆ interiorCell) :
    EqOn (periodize χ) χ square := by
  intro x hx
  have outside : ∀ k : ℤ × ℤ, k ≠ (0, 0) → χ (translate k x) = 0 := by
    intro k hk
    by_contra hne
    have inside := hs (subset_tsupport χ hne)
    have hx' : x.1 ∈ Icc 0 period ∧ x.2 ∈ Icc 0 period := hx
    have h1 := int_translate_eq_zero hx'.1 inside.1
    have h2 := int_translate_eq_zero hx'.2 inside.2
    exact hk (Prod.ext h1 h2)
  rw [periodize, finsum_eq_single _ (0, 0) outside]
  simp [translate]

/-- Any smooth test compactly supported in the open cell has a smooth periodic extension,
including agreement on all four seams of the closed physical square. -/
theorem exists_periodic_extension {χ : (ℝ × ℝ) → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (_hc : HasCompactSupport χ)
    (hs : tsupport χ ⊆ Ioo 0 period ×ˢ Ioo 0 period) :
    ∃ χp, IsHorizontalTest χp ∧ EqOn χp χ square := by
  exact ⟨periodize χ, ⟨periodize_contDiff hχ hs, periodize_periodic_x χ,
    periodize_periodic_y χ⟩, periodize_eqOn hs⟩

end
end Navier.Semantics.FreeSurfaceWeakHorizontalPeriodization
