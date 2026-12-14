import Mhd.Hall.Layer.Evolution

/-! Optimize over reference cutoffs, including zero energy and zero inverse defect. -/

noncomputable section

namespace Mhd.HallLayer.SpectralCut

open Propagation

/-- The infimum need not be attained, in particular for equal inverses. -/
def envelope (η τ : ℝ) : ℝ := sInf (cost η τ '' Set.Ioi 0)

variable {η τ r : ℝ}

theorem envelope_le (hη : 0 ≤ η) (hτ : 0 ≤ τ) (hr : 0 < r) :
    envelope η τ ≤ cost η τ r := by
  refine csInf_le ?_ ⟨r, hr, rfl⟩
  refine ⟨0, ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  change 0 < s at hs
  unfold cost
  positivity

private theorem minimize {x e : ℝ} (he : 0 ≤ e)
    (h : ∀ r, 0 < r → x ≤ cost η τ r * e) : x ≤ envelope η τ * e := by
  rcases he.eq_or_lt with he | he
  · simpa [← he] using h 1 one_pos
  apply (div_le_iff₀ he).mp
  refine le_csInf ⟨_, 1, Set.mem_Ioi.mpr (one_pos : (0 : ℝ) < 1), rfl⟩ ?_
  rintro _ ⟨r, hr, rfl⟩
  exact (div_le_iff₀ he).mpr (h r hr)

/-- Choosing r = η^(-1/4) retains the two smaller endpoint transfers. -/
theorem quarter_power (hη : 0 ≤ η) (hτ : 0 ≤ τ) :
    envelope η τ ≤ (2 + τ + 2 * √η) * √(√η) := by
  rcases hη.eq_or_lt with h | h
  · subst η
    simp only [Real.sqrt_zero, mul_zero]
    apply le_of_forall_pos_le_add
    intro δ hδ
    refine (envelope_le le_rfl hτ (show 0 < 2 / δ by positivity)).trans_eq ?_
    simp only [cost, zero_mul, mul_zero, add_zero, zero_add]
    field_simp
  let s := √(√η)
  have hs : 0 < s := by unfold s; positivity
  have hsq : s ^ 2 = √η := Real.sq_sqrt (Real.sqrt_nonneg η)
  have hpow : s ^ 4 = η := by rw [show 4 = 2 * 2 from rfl, pow_mul, hsq, Real.sq_sqrt hη]
  refine (envelope_le hη hτ (inv_pos.mpr hs)).trans_eq ?_
  change cost η τ s⁻¹ = (2 + τ + 2 * √η) * s
  rw [cost, ← hsq, ← hpow]
  field_simp
  ring

/-- The cell inverse defect yields a half-power spatial allowance. -/
theorem half_power {ε c : ℝ} (hε : 0 ≤ ε) (hc : 0 < c) (hτ : 0 ≤ τ) :
    envelope (ε ^ 2 / (4 * c)) τ ≤
      (2 + τ + 2 * (ε / √(4 * c))) * (√ε / √(√(4 * c))) := by
  refine (quarter_power (by positivity) hτ).trans_eq ?_
  rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hε, Real.sqrt_div hε]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] {A B : E →ₗ[ℂ] E}

theorem Comparison.flow_le (h : Comparison A B η) {u v : ℝ → E} {g t : ℝ}
    (hu : Flow A g u) (hv : Flow B g v) (init : v 0 = u 0) (ht : 0 ≤ t) :
    ‖u t - v t‖ ≤ envelope η (t * |g|) * √(energy A (u 0)) :=
  minimize (Real.sqrt_nonneg _) fun _ hr ↦ h.flow hu hv init ht hr

theorem Comparison.midpoint_schedule_le (h : Comparison A B η) {u v : ℕ → E} {d : ℕ → ℝ}
    (hu : Schedule A d u) (hv : Schedule B d v) (init : v 0 = u 0) (m : ℕ) :
    ‖u m - v m‖ ≤ envelope η (∑ j ∈ Finset.range m, |d j|) * √(energy A (u 0)) :=
  minimize (Real.sqrt_nonneg _) fun _ hr ↦ h.midpoint_schedule hu hv init m hr

theorem Comparison.midpoint_le (h : Comparison A B η) {u v : ℕ → E} {d : ℝ}
    (hu : Steps A d u) (hv : Steps B d v) (init : v 0 = u 0) (m : ℕ) :
    ‖u m - v m‖ ≤ envelope η (m * |d|) * √(energy A (u 0)) :=
  minimize (Real.sqrt_nonneg _) fun _ hr ↦ h.midpoint hu hv init m hr

end Mhd.HallLayer.SpectralCut
