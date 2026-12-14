import Mhd.Kyp.Hall.Locality.PhysicalGaugeLocal
import Mhd.Kyp.Hall.Locality.PhysicalGaugeBudget

/-!
# Four complementary polynomials with independent local costs

The least total trace is the sum of the least local traces. Maximizing
the endpoint score over the unit sublevel also covers the case where
all complementary polynomials are forced to vanish.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint
noncomputable section

open Sampled Finset

variable {m R : ℕ}

namespace Complement

def totalGauge (h : Complement m R) : ℝ :=
  ∑ i, gauge (gap (m := m) i) (h.atNode i)

theorem totalGauge_minimum (h : Complement m R) :
    IsLeast {t | ∃ b f : Fin (m/2) → ℝ,
      (∀ i, (scaled (gap (m := m) i) (h.atNode i) (b i) (f i)).PSD) ∧
      normalizedTrace m (h.tuple b f) = t} h.totalGauge := by
  constructor
  · choose b f hp ht using fun i => gauge_attained (gap_pos (m := m) i) (h.atNode i)
    exact ⟨b,f,hp,sum_congr rfl fun i _ => ht i⟩
  rintro _ ⟨b,f,hp,rfl⟩
  exact sum_le_sum fun i _ => gauge_le (gap_pos i) (hp i)

theorem normalized_iff (h : Complement m R) (hm : 2 ≤ m) :
    h.normalized ↔ h.totalGauge ≤ 1 := by
  constructor
  · rintro ⟨b,f,hp,ht⟩
    exact h.totalGauge_minimum.2 ⟨b,f,hp,by rwa [tuple_trace]⟩
  intro ht
  obtain ⟨b,f,hp,he⟩ := h.totalGauge_minimum.1
  exact h.normalized_of_budget hm hp (he.trans_le ht)

end Complement

/-- Only the four polynomials remain in the global optimization. -/
theorem Margin.gauge_optimum (hm : 2 ≤ m) (R : ℕ) :
    ∃ s, IsGreatest {s | ∃ h : Complement m R, h.totalGauge ≤ 1 ∧ h.score = s} s ∧
      IsGreatest {t | Admits m R t} (1/5 - 3/10*s) ∧
      (Fits m R ↔ s < 2/3) ∧ (ClosedFits m R ↔ s ≤ 2/3) := by
  simpa only [Complement.normalized_iff _ hm] using Margin.score_optimum hm R

end
end Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint
