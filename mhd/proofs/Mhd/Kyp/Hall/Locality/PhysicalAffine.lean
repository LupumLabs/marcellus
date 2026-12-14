import Mhd.Kyp.Hall.Locality.PhysicalAffineSamples
import Mhd.Kyp.Hall.Locality.PhysicalAffineStencil

/-!
# Exact feasibility at a prescribed radius

Test four real polynomials on the distinct live squared frequencies.
The test uses two strict order-two inequalities at each sample and has
no rate parameter. A passing design realizes every sufficiently small
positive inverse rate on the original cycle.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Physical.Affine
noncomputable section

open Mhd.HallCycle Sampled Filter Topology

variable {m R : ℕ}

theorem Design.realize [NeZero (2*m)] (hm : 3 ≤ m) (D : Design R)
    (h : ∀ k, D.Passes (gap (m := m) k)) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, Radius R (m := m) (D.matrix r) ∧
      Admissible (D.matrix (m := m) r) ∧ Strict (m := m) 0 r⁻¹ (D.matrix r) := by
  obtain ⟨w⟩ := waves_nonempty m
  have all : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ i, w.s i ≠ 0 →
      ModeTrial (w.s i) r⁻¹ (D.block r (w.s i)) := by
    apply eventually_all.mpr
    intro i
    by_cases hi : w.s i = 0
    · simp [hi]
    obtain ⟨k,hk⟩ := grid w hm i hi
    have e : gap (m := m) k = w.s i^2 := by rw [gap,← hk]; ring
    have hp := h k
    rw [e,Design.Passes,test_iff] at hp
    filter_upwards [Physical.Affine.sufficient hp] with r hr
    exact fun _ => hr
  filter_upwards [all] with r hr
  exact ⟨D.radius r,w.of_action hm (D.action r w) hr⟩

theorem Fits.strict (hm : 3 ≤ m) (h : Fits m R) : (localStrictRates m R).Nonempty := by
  haveI : NeZero (2*m) := ⟨by omega⟩
  obtain ⟨D,hD⟩ := h
  obtain ⟨r,hr,he⟩ := ((eventually_mem_nhdsWithin : ∀ᶠ r in 𝓝[>] (0:ℝ), r ∈ Set.Ioi 0).and
    (D.realize hm hD)).exists
  exact ⟨r⁻¹,inv_pos.mpr hr,inferInstance,D.matrix r,he⟩

theorem weak_iff (hm : 3 ≤ m) : (localWeakRates m R).Nonempty ↔ Fits m R := by
  haveI : NeZero (2*m) := ⟨by omega⟩
  obtain ⟨w⟩ := waves_nonempty m
  exact ⟨fun h => fits_of_check w hm (check_of_weak w hm h),
    fun h => (h.strict hm).mono (local_subset m R)⟩

theorem strict_iff (hm : 3 ≤ m) : (localStrictRates m R).Nonempty ↔ Fits m R :=
  ⟨fun h => (weak_iff hm).mp (h.mono (local_subset m R)),Fits.strict hm⟩

theorem check_iff [NeZero (2*m)] (w : Waves m) (hm : 3 ≤ m) :
    Check w R ↔ Fits m R :=
  ⟨fits_of_check w hm,fun h => check_of_weak w hm ((weak_iff hm).mpr h)⟩

end
end Mhd.Kyp.Hall.Model.Cycle.Physical.Affine
