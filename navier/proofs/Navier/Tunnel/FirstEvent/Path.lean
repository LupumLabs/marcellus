import Navier.Tunnel.FirstEvent.Certificate
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Order.Compact

/-! Local integral dynamics and the corridor bootstrap through the last available time. -/

namespace Navier.Tunnel.FirstEvent

open Set MeasureTheory

structure Path where
  position : ℝ → Point
  ambientVelocity : ℝ → Point
  lateralCommand : ℝ → ℝ
  endTime : ℝ

def Point.withLateralCommand (ambient : Point) (command : ℝ) : Point
  | .x => ambient .x
  | .y => ambient .y + command
  | .z => ambient .z

def Path.velocity (p : Path) (t : ℝ) : Point :=
  (p.ambientVelocity t).withLateralCommand (p.lateralCommand t)

/-- `endTime` is the last available time. The integral law is only required on compact
intervals before that time. Continuity supplies the terminal value. -/
structure Path.Follows (p : Path) (c : Certificate) : Prop where
  normalized : p.position 0 = c.start
  end_nonneg : 0 ≤ p.endTime
  continuous_path : ContinuousOn p.position (Icc 0 p.endTime)
  integral_law : ∀ i {s t : ℝ}, 0 ≤ s → s ≤ t → t < p.endTime →
    IntervalIntegrable (fun u => p.velocity u i) volume s t ∧
    p.position t i - p.position s i = ∫ u in s..t, p.velocity u i
  /-- The trace assumption is local in both position and time. -/
  local_enclosure : ∀ i, ∀ᵐ t ∂volume,
    0 ≤ t → t < p.endTime → t ≤ c.latest → c.corridor.Contains (p.position t) →
    c.velocityLower i ≤ p.velocity t i ∧ p.velocity t i ≤ c.velocityUpper i

namespace Path.Follows

variable {p : Path} {c : Certificate}

/-- Integrate on the covered interior of the segment and extend to its endpoint. -/
private theorem displacement_of_covered (h : p.Follows c) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (htEnd : t ≤ p.endTime) (htLatest : t ≤ c.latest)
    (covered : ∀ u ∈ Ioo s t, c.corridor.Contains (p.position u)) (i : Axis) :
    c.velocityLower i * (t - s) ≤ p.position t i - p.position s i ∧
      p.position t i - p.position s i ≤ c.velocityUpper i * (t - s) := by
  rcases hst.eq_or_lt with rfl | hst
  · simp
  have before_end : ∀ r ∈ Ico s t,
      c.velocityLower i * (r - s) ≤ p.position r i - p.position s i ∧
        p.position r i - p.position s i ≤ c.velocityUpper i * (r - s) := by
    intro r hr
    obtain ⟨integrable, law⟩ := h.integral_law i hs hr.1 (hr.2.trans_le htEnd)
    have enclosure : ∀ᵐ u ∂(volume.restrict (Icc s r)),
        c.velocityLower i ≤ p.velocity u i ∧ p.velocity u i ≤ c.velocityUpper i := by
      rw [← Measure.restrict_congr_set (Ioo_ae_eq_Icc (μ := volume) (a := s) (b := r))]
      filter_upwards [ae_restrict_of_ae (h.local_enclosure i), ae_restrict_mem measurableSet_Ioo]
        with u hu hui
      have hut := hui.2.trans hr.2
      exact hu (hs.trans hui.1.le) (hut.trans_le htEnd) (hut.le.trans htLatest)
        (covered u ⟨hui.1, hut⟩)
    have lower := intervalIntegral.integral_mono_ae_restrict hr.1
      intervalIntegrable_const integrable (enclosure.mono fun _ h => h.1)
    have upper := intervalIntegral.integral_mono_ae_restrict hr.1
      integrable intervalIntegrable_const (enclosure.mono fun _ h => h.2)
    simpa only [← law, intervalIntegral.integral_const, smul_eq_mul, mul_comm (r - s)]
      using And.intro lower upper
  have continuous_delta : ContinuousOn (fun u => p.position u i - p.position s i)
      (closure (Ico s t)) := by
    rw [closure_Ico hst.ne]
    exact (((continuous_apply i).comp_continuousOn h.continuous_path).sub
      continuousOn_const).mono (Icc_subset_Icc hs htEnd)
  have at_right : t ∈ closure (Ico s t) := by
    rw [closure_Ico hst.ne]
    exact ⟨hst.le, le_rfl⟩
  have continuous_lower : Continuous (fun u : ℝ => c.velocityLower i * (u - s)) :=
    continuous_const.mul (continuous_id.sub continuous_const)
  have continuous_upper : Continuous (fun u : ℝ => c.velocityUpper i * (u - s)) :=
    continuous_const.mul (continuous_id.sub continuous_const)
  exact ⟨le_on_closure (fun r hr => (before_end r hr).1)
      continuous_lower.continuousOn continuous_delta at_right,
    le_on_closure (fun r hr => (before_end r hr).2)
      continuous_delta continuous_upper.continuousOn at_right⟩

private theorem tube_of_covered (h : p.Follows c) {t : ℝ}
    (ht : t ∈ Icc 0 (min p.endTime c.latest))
    (covered : ∀ u ∈ Ioo 0 t, c.corridor.Contains (p.position u)) :
    c.InTube t (p.position t) := by
  intro i
  obtain ⟨lower, upper⟩ := h.displacement_of_covered le_rfl ht.1
    (ht.2.trans (min_le_left ..)) (ht.2.trans (min_le_right ..)) covered i
  rw [h.normalized, sub_zero] at lower upper
  exact ⟨le_sub_iff_add_le'.mp lower, sub_le_iff_le_add'.mp upper⟩

private theorem isOpen_corridor (box : OpenBox) : IsOpen {p | box.Contains p} := by
  let coord (i : Axis) := (fun p : Point => p i) ⁻¹' Ioo (box.lower i) (box.upper i)
  have coord_open (i : Axis) : IsOpen (coord i) := isOpen_Ioo.preimage (continuous_apply i)
  have eq : {p | box.Contains p} = coord .x ∩ (coord .y ∩ coord .z) := by
    ext p
    change (∀ i, p ∈ coord i) ↔ p ∈ coord .x ∧ p ∈ coord .y ∧ p ∈ coord .z
    constructor
    · intro hp
      exact ⟨hp .x, hp .y, hp .z⟩
    · intro hp i
      cases i with
      | x => exact hp.1
      | y => exact hp.2.1
      | z => exact hp.2.2
  rw [eq]
  exact (coord_open .x).inter ((coord_open .y).inter (coord_open .z))

/-- Exiting the validation corridor would have a first time. Integrating only
before that time puts its endpoint strictly inside the corridor, a contradiction. -/
theorem stays_in_corridor (h : p.Follows c) (arithmetic : c.Arithmetic) {t : ℝ}
    (ht : t ∈ Icc 0 (min p.endTime c.latest)) : c.corridor.Contains (p.position t) := by
  classical
  let available := Icc 0 (min p.endTime c.latest)
  let bad := available ∩ p.position ⁻¹' {q | c.corridor.Contains q}ᶜ
  have available_closed : IsClosed available := isClosed_Icc
  have on_available : ContinuousOn p.position available :=
    h.continuous_path.mono (Icc_subset_Icc le_rfl (min_le_left ..))
  have bad_closed : IsClosed bad := on_available.preimage_isClosed_of_isClosed available_closed
    (isOpen_corridor c.corridor).isClosed_compl
  have bad_compact : IsCompact bad := isCompact_Icc.of_isClosed_subset bad_closed inter_subset_left
  by_contra outside
  obtain ⟨exit, hexit, first⟩ := bad_compact.exists_isLeast ⟨t, ht, outside⟩
  have pre_exit : ∀ u ∈ Ioo 0 exit, c.corridor.Contains (p.position u) := by
    intro u hu
    by_contra hOutside
    have huBad : u ∈ bad := ⟨⟨hu.1.le, hu.2.le.trans hexit.1.2⟩, hOutside⟩
    exact hu.2.not_ge (first huBad)
  exact hexit.2 (arithmetic.contains_of_tube hexit.1.1 (hexit.1.2.trans (min_le_right ..))
    (h.tube_of_covered hexit.1 pre_exit))

theorem tube (h : p.Follows c) (arithmetic : c.Arithmetic) {t : ℝ}
    (ht : t ∈ Icc 0 (min p.endTime c.latest)) : c.InTube t (p.position t) :=
  h.tube_of_covered ht fun _ hu => h.stays_in_corridor arithmetic ⟨hu.1.le, hu.2.le.trans ht.2⟩

theorem forward_displacement (h : p.Follows c) (arithmetic : c.Arithmetic) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ min p.endTime c.latest) :
    c.velocityLower .x * (t - s) ≤ c.signedProgress (p.position t) -
      c.signedProgress (p.position s) := by
  have covered : ∀ u ∈ Ioo s t, c.corridor.Contains (p.position u) :=
    fun _ hu => h.stays_in_corridor arithmetic ⟨hs.trans hu.1.le, hu.2.le.trans ht⟩
  have lower := (h.displacement_of_covered hs hst (ht.trans (min_le_left ..))
    (ht.trans (min_le_right ..)) covered .x).1
  simpa only [Certificate.signedProgress, sub_sub_sub_cancel_right] using lower

theorem signedProgress_strictMonoOn (h : p.Follows c) (arithmetic : c.Arithmetic) :
    StrictMonoOn (fun t => c.signedProgress (p.position t)) (Icc 0 (min p.endTime c.latest)) := by
  intro s hs t ht hst
  exact sub_pos.mp ((mul_pos arithmetic.forward (sub_pos.mpr hst)).trans_le
    (h.forward_displacement arithmetic hs.1 hst.le ht.2))

end Path.Follows

end Navier.Tunnel.FirstEvent
