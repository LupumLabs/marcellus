import Navier.Tunnel.FirstEvent.Theorem
import Mathlib.Tactic.Linarith

/-! First finish from coordinatewise L¹ velocity errors about an affine motion. -/

namespace Navier.Tunnel.FirstEvent.Integrated

open Set MeasureTheory

structure Certificate where
  start : Point
  corridor : OpenBox
  velocity : Point
  radius : Point
  finish : ℝ
  gateLower : ℝ
  gateUpper : ℝ
  earliest : ℝ
  latest : ℝ
  horizon : ℝ

namespace Certificate

/-- The prior course type supplies the geometry and event predicates. Its two rate slots
hold the nominal slope for that projection. The integrated argument uses its own arithmetic
and dynamics contracts. -/
def toCourse (c : Certificate) : FirstEvent.Certificate where
  start := c.start
  corridor := c.corridor
  velocityLower := c.velocity
  velocityUpper := c.velocity
  finish := c.finish
  gateLower := c.gateLower
  gateUpper := c.gateUpper
  earliest := c.earliest
  latest := c.latest
  horizon := c.horizon

def nominal (c : Certificate) (t : ℝ) (i : Axis) : ℝ := c.start i + c.velocity i * t

def InTube (c : Certificate) (t : ℝ) (q : Point) : Prop :=
  ∀ i, |q i - c.nominal t i| ≤ c.radius i

/-- Finite inequalities for the entire affine sweep and the two finish tests. -/
structure Arithmetic (c : Certificate) : Prop where
  earliest_nonneg : 0 ≤ c.earliest
  time_order : c.earliest ≤ c.latest
  by_horizon : c.latest ≤ c.horizon
  radius_nonneg : ∀ i, 0 ≤ c.radius i
  finish_excluded : c.start .x + max 0 (c.velocity .x * c.earliest) + c.radius .x < c.finish
  finish_forced : c.finish ≤ c.nominal c.latest .x - c.radius .x
  corridor_lower : ∀ i,
    c.corridor.lower i < c.start i + min 0 (c.velocity i * c.latest) - c.radius i
  corridor_upper : ∀ i,
    c.start i + max 0 (c.velocity i * c.latest) + c.radius i < c.corridor.upper i
  gate_order : c.gateLower ≤ c.gateUpper

def terminalLower (c : Certificate) : ℝ :=
  min (c.nominal c.earliest .y) (c.nominal c.latest .y) - c.radius .y

def terminalUpper (c : Certificate) : ℝ :=
  max (c.nominal c.earliest .y) (c.nominal c.latest .y) + c.radius .y

def Certifies (c : Certificate) : FinishClass → Prop
  | .gateHit => c.gateLower ≤ c.terminalLower ∧ c.terminalUpper ≤ c.gateUpper
  | .gateMiss => c.terminalUpper < c.gateLower ∨ c.gateUpper < c.terminalLower

variable {c : Certificate} {q : Point} {t : ℝ}

private theorem slope_bounds (v : ℝ) {a b t : ℝ} (ha : a ≤ t) (hb : t ≤ b) :
    min (v * a) (v * b) ≤ v * t ∧ v * t ≤ max (v * a) (v * b) := by
  rcases le_total v 0 with hv | hv
  · exact ⟨(min_le_right ..).trans (mul_le_mul_of_nonpos_left hb hv),
      (mul_le_mul_of_nonpos_left ha hv).trans (le_max_left ..)⟩
  · exact ⟨(min_le_left ..).trans (mul_le_mul_of_nonneg_left ha hv),
      (mul_le_mul_of_nonneg_left hb hv).trans (le_max_right ..)⟩

theorem Arithmetic.latest_nonneg (h : c.Arithmetic) : 0 ≤ c.latest :=
  h.earliest_nonneg.trans h.time_order

theorem Arithmetic.contains (h : c.Arithmetic) (ht : t ∈ Icc 0 c.latest)
    (tube : c.InTube t q) : c.corridor.Contains q := by
  intro i
  have position := abs_le.mp (tube i)
  have sweep := slope_bounds (c.velocity i) ht.1 ht.2
  rw [mul_zero] at sweep
  unfold nominal at position
  exact ⟨(h.corridor_lower i).trans_le (by linarith only [position.1, sweep.1]),
    (show q i ≤ c.start i + max 0 (c.velocity i * c.latest) + c.radius i by
      linarith only [position.2, sweep.2]).trans_lt (h.corridor_upper i)⟩

theorem Arithmetic.incoming (h : c.Arithmetic) (ht : t ∈ Icc 0 c.earliest)
    (tube : c.InTube t q) : q .x < c.finish := by
  have sweep := (slope_bounds (c.velocity .x) ht.1 ht.2).2
  rw [mul_zero] at sweep
  have position := (abs_le.mp (tube .x)).2
  unfold nominal at position
  exact (show q .x ≤ c.start .x + max 0 (c.velocity .x * c.earliest) + c.radius .x by
    linarith only [position, sweep]).trans_lt h.finish_excluded

theorem terminal_bounds (ht : t ∈ Icc c.earliest c.latest) (tube : c.InTube t q) :
    c.terminalLower ≤ q .y ∧ q .y ≤ c.terminalUpper := by
  have sweep := slope_bounds (c.velocity .y) ht.1 ht.2
  have position := abs_le.mp (tube .y)
  rw [terminalLower, terminalUpper, nominal, nominal,
    min_add_add_left, max_add_add_left]
  unfold nominal at position
  exact ⟨by linarith only [position.1, sweep.1], by linarith only [position.2, sweep.2]⟩

theorem classify {cls : FinishClass} (certifies : c.Certifies cls)
    (lo : c.terminalLower ≤ q .y) (hi : q .y ≤ c.terminalUpper) :
    c.toCourse.HasClass (q .y) cls := by
  cases cls with
  | gateHit => exact ⟨certifies.1.trans lo, hi.trans certifies.2⟩
  | gateMiss =>
    intro hit
    rcases certifies with left | right
    · exact (hi.trans_lt left).not_ge hit.1
    · exact (right.trans_le lo).not_ge hit.2

end Certificate

/-- The path is given through its last available value. For any covered open prefix
strictly before that end, its velocity trace is integrable and drives the displacement. -/
structure Dynamics (p : Path) (c : Certificate) : Prop where
  normalized : p.position 0 = c.start
  end_nonneg : 0 ≤ p.endTime
  continuous_path : ContinuousOn p.position (Icc 0 p.endTime)
  integral_law : ∀ i {t : ℝ}, 0 ≤ t → t < p.endTime → t ≤ c.latest →
    (∀ u ∈ Ioo 0 t, c.corridor.Contains (p.position u)) →
    IntervalIntegrable (fun u => p.velocity u i) volume 0 t ∧
      p.position t i - p.position 0 i = ∫ u in 0..t, p.velocity u i

/-- An integrable nonnegative rate cap with a separate total for each coordinate. -/
structure Budget (latest : ℝ) (radius : Point) where
  rate : ℝ → Point
  integrable : ∀ i, IntervalIntegrable (fun u => rate u i) volume 0 latest
  nonneg : ∀ i, 0 ≤ᵐ[volume.restrict (Ioc 0 latest)] (fun u => rate u i)
  total_le : ∀ i, (∫ u in 0..latest, rate u i) ≤ radius i

/-- The bound applies to the actual trace whenever the probe is in the corridor. -/
def Budget.Encloses {c : Certificate} (e : Budget c.latest c.radius) (p : Path) : Prop :=
  ∀ i, ∀ᵐ t ∂volume, 0 ≤ t → t < p.endTime → t ≤ c.latest →
    c.corridor.Contains (p.position t) → |p.velocity t i - c.velocity i| ≤ e.rate t i

variable {p : Path} {c : Certificate} {g : Geometry} {cls : FinishClass}

private theorem isOpen_box (box : OpenBox) : IsOpen {q | box.Contains q} := by
  let coord (i : Axis) := (fun q : Point => q i) ⁻¹' Ioo (box.lower i) (box.upper i)
  have coord_open (i : Axis) : IsOpen (coord i) := isOpen_Ioo.preimage (continuous_apply i)
  have eq : {q | box.Contains q} = coord .x ∩ (coord .y ∩ coord .z) := by
    ext q
    change (∀ i, q ∈ coord i) ↔ q ∈ coord .x ∧ q ∈ coord .y ∧ q ∈ coord .z
    exact ⟨fun h => ⟨h .x, h .y, h .z⟩,
      fun h i => match i with | .x => h.1 | .y => h.2.1 | .z => h.2.2⟩
  rw [eq]
  exact (coord_open .x).inter ((coord_open .y).inter (coord_open .z))

namespace Dynamics

private theorem tube_of_covered (h : Dynamics p c) (arithmetic : c.Arithmetic)
    (e : Budget c.latest c.radius) (enclosure : e.Encloses p) {t : ℝ}
    (ht : t ∈ Icc 0 (min p.endTime c.latest))
    (covered : ∀ u ∈ Ioo 0 t, c.corridor.Contains (p.position u)) : c.InTube t (p.position t) := by
  intro i
  rcases ht.1.eq_or_lt with rfl | ht0
  · simpa only [h.normalized, Certificate.nominal, mul_zero, add_zero, sub_self, abs_zero]
      using arithmetic.radius_nonneg i
  have before_end : ∀ r ∈ Ico 0 t, |p.position r i - c.nominal r i| ≤ c.radius i := by
    intro r hr
    have hr_latest := hr.2.le.trans (ht.2.trans (min_le_right ..))
    have hr_end := hr.2.trans_le (ht.2.trans (min_le_left ..))
    obtain ⟨integrable, law⟩ := h.integral_law i hr.1 hr_end hr_latest
      (fun u hu => covered u ⟨hu.1, hu.2.trans hr.2⟩)
    have error_integrable := integrable.sub (intervalIntegrable_const (c := c.velocity i))
    have error_bound : ∀ᵐ u ∂volume.restrict (Icc 0 r),
        |p.velocity u i - c.velocity i| ≤ e.rate u i := by
      rw [← Measure.restrict_congr_set (Ioo_ae_eq_Icc (μ := volume) (a := 0) (b := r))]
      filter_upwards [ae_restrict_of_ae (enclosure i), ae_restrict_mem measurableSet_Ioo]
        with u hu hui
      exact hu hui.1.le (hui.2.trans hr_end) (hui.2.le.trans hr_latest)
        (covered u ⟨hui.1, hui.2.trans hr.2⟩)
    have rate_integrable : IntervalIntegrable (fun u => e.rate u i) volume 0 r :=
      (e.integrable i).mono_set
      (by simpa only [uIcc_of_le hr.1, uIcc_of_le arithmetic.latest_nonneg] using
        Icc_subset_Icc le_rfl hr_latest)
    have error_integral : (∫ u in 0..r, p.velocity u i - c.velocity i) =
        p.position r i - c.nominal r i := by
      rw [intervalIntegral.integral_sub integrable intervalIntegrable_const, ← law, h.normalized,
        intervalIntegral.integral_const, smul_eq_mul, sub_zero, Certificate.nominal]
      linarith only [mul_comm r (c.velocity i)]
    calc
      |p.position r i - c.nominal r i| = |∫ u in 0..r, p.velocity u i - c.velocity i| :=
        congrArg abs error_integral.symm
      _ ≤ ∫ u in 0..r, |p.velocity u i - c.velocity i| :=
        intervalIntegral.abs_integral_le_integral_abs hr.1
      _ ≤ ∫ u in 0..r, e.rate u i :=
        intervalIntegral.integral_mono_ae_restrict hr.1 error_integrable.abs rate_integrable error_bound
      _ ≤ ∫ u in 0..c.latest, e.rate u i :=
        intervalIntegral.integral_mono_interval le_rfl hr.1 hr_latest (e.nonneg i) (e.integrable i)
      _ ≤ c.radius i := e.total_le i
  have continuous_error : ContinuousOn (fun u => |p.position u i - c.nominal u i|)
      (closure (Ico 0 t)) := by
    rw [closure_Ico ht0.ne]
    apply ContinuousOn.abs
    exact (((continuous_apply i).comp_continuousOn h.continuous_path).mono
      (Icc_subset_Icc le_rfl (ht.2.trans (min_le_left ..)))).sub
      (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
  have at_right : t ∈ closure (Ico 0 t) := by
    rw [closure_Ico ht0.ne]
    exact ⟨ht.1, le_rfl⟩
  exact le_on_closure before_end continuous_error continuousOn_const at_right

/-- A first exit would be an available endpoint with a covered open prefix. Its integrated
error puts that endpoint strictly inside, excluding the exit. -/
theorem stays_in_corridor (h : Dynamics p c) (arithmetic : c.Arithmetic)
    (e : Budget c.latest c.radius) (enclosure : e.Encloses p) {t : ℝ}
    (ht : t ∈ Icc 0 (min p.endTime c.latest)) : c.corridor.Contains (p.position t) := by
  classical
  let available := Icc 0 (min p.endTime c.latest)
  let outside := available ∩ p.position ⁻¹' {q | c.corridor.Contains q}ᶜ
  have continuous_available : ContinuousOn p.position available :=
    h.continuous_path.mono (Icc_subset_Icc le_rfl (min_le_left ..))
  have closed : IsClosed outside := continuous_available.preimage_isClosed_of_isClosed
    isClosed_Icc (isOpen_box c.corridor).isClosed_compl
  have compact : IsCompact outside := isCompact_Icc.of_isClosed_subset closed inter_subset_left
  by_contra hOutside
  obtain ⟨exit, hexit, least⟩ := compact.exists_isLeast ⟨t, ht, hOutside⟩
  have pre_exit : ∀ u ∈ Ioo 0 exit, c.corridor.Contains (p.position u) := by
    intro u hu
    by_contra huOutside
    exact hu.2.not_ge (least (show u ∈ outside from
      ⟨⟨hu.1.le, hu.2.le.trans hexit.1.2⟩, huOutside⟩))
  exact hexit.2 (arithmetic.contains ⟨hexit.1.1, hexit.1.2.trans (min_le_right ..)⟩
    (h.tube_of_covered arithmetic e enclosure hexit.1 pre_exit))

theorem tube (h : Dynamics p c) (arithmetic : c.Arithmetic)
    (e : Budget c.latest c.radius) (enclosure : e.Encloses p) {t : ℝ}
    (ht : t ∈ Icc 0 (min p.endTime c.latest)) : c.InTube t (p.position t) :=
  h.tube_of_covered arithmetic e enclosure ht fun _ hu =>
    h.stays_in_corridor arithmetic e enclosure ⟨hu.1.le, hu.2.le.trans ht.2⟩

end Dynamics

/-- Strictly within the active fluid, away from wall, open-end and solid contact. -/
structure Interior (g : Geometry) (q : Point) : Prop where
  tunnel : g.tunnel.Contains q
  active : q ∈ g.activeFluid
  outside_solid : ¬ g.SolidContact q

theorem Interior.safe {q : Point} {t : ℝ} (h : Interior g q) (ht : t < c.horizon) :
    g.Safe c.toCourse q t := ⟨h.tunnel, h.active, h.outside_solid, ht⟩

/-- The deadline admits equality for a finish inside the active fluid. -/
structure FinishAt (g : Geometry) (c : Certificate) (q : Point) (t : ℝ) : Prop where
  interior : Interior g q
  on_plane : q .x = c.finish
  by_horizon : t ≤ c.horizon

/-- At the deadline, an active probe times out in the absence of a finish contact. -/
def TimeoutAt (g : Geometry) (c : Certificate) (q : Point) (t : ℝ) : Prop :=
  Interior g q ∧ t = c.horizon ∧ q .x ≠ c.finish

theorem FinishAt.noTimeout {q : Point} {t : ℝ} (h : FinishAt g c q t) : ¬ TimeoutAt g c q t :=
  fun timeout => timeout.2.2 h.on_plane

structure FirstFinish (g : Geometry) (c : Certificate) (p : Path) (cls : FinishClass)
    (τ : ℝ) : Prop where
  time_bounds : τ ∈ Icc c.earliest c.latest
  time_available : τ ≤ p.endTime
  at_finish : FinishAt g c (p.position τ) τ
  incoming_before : ∀ t ∈ Ico 0 τ, p.position t .x < c.finish
  fluid_prefix : ∀ t ∈ Icc 0 τ, Interior g (p.position t)
  lateral_bounds : c.terminalLower ≤ p.position τ .y ∧ p.position τ .y ≤ c.terminalUpper
  gate_class : c.toCourse.HasClass (p.position τ .y) cls

theorem FirstFinish.noEventBefore {cls : FinishClass} {τ t : ℝ} (h : FirstFinish g c p cls τ)
    (ht : t ∈ Ico 0 τ) : ¬ g.PhysicalEvent c.toCourse (p.position t) := by
  intro event
  have safe := (h.fluid_prefix t ⟨ht.1, ht.2.le⟩).safe (c := c)
    (ht.2.trans_le h.at_finish.by_horizon)
  exact (h.incoming_before t ht).ne (safe.finish_of_event event)

/-- A path is either supplied through the end of the tested window or can stop early
only at a physical event. -/
def Available (p : Path) (g : Geometry) (c : Certificate) : Prop :=
  c.latest ≤ p.endTime ∨ p.Prolongs g c.toCourse

/-- Continuity gives a finish contact. Compactness singles out the first such contact
even when the streamwise coordinate reverses direction. -/
theorem firstFinish (arithmetic : c.Arithmetic) (gate : c.Certifies cls)
    (coverage : g.Covers c.toCourse) (dynamics : Dynamics p c)
    (e : Budget c.latest c.radius) (enclosure : e.Encloses p) (available : Available p g c) :
    ∃ τ, FirstFinish g c p cls τ := by
  let b := min p.endTime c.latest
  have hb0 : 0 ≤ b := le_min dynamics.end_nonneg arithmetic.latest_nonneg
  have interior : ∀ t ∈ Icc 0 b, Interior g (p.position t) := by
    intro t ht
    have inside := dynamics.stays_in_corridor arithmetic e enclosure ht
    exact ⟨coverage.interior inside, coverage.active inside, coverage.empty inside⟩
  have initial : p.position 0 .x < c.finish :=
    arithmetic.incoming ⟨le_rfl, arithmetic.earliest_nonneg⟩
      (dynamics.tube arithmetic e enclosure ⟨le_rfl, hb0⟩)
  have final : c.finish ≤ p.position b .x := by
    by_cases hEnd : c.latest ≤ p.endTime
    · have he : b = c.latest := min_eq_right hEnd
      have lower := (abs_le.mp (dynamics.tube arithmetic e enclosure ⟨hb0, le_rfl⟩ .x)).1
      rw [he] at lower
      rw [he]
      exact arithmetic.finish_forced.trans (by linarith only [lower])
    · have hEnd' : p.endTime < c.latest := lt_of_not_ge hEnd
      have he : b = p.endTime := min_eq_left hEnd'.le
      have prolongs := available.resolve_left hEnd
      have before_horizon := hEnd'.trans_le arithmetic.by_horizon
      have event := prolongs before_horizon
      have safe := (interior b ⟨hb0, le_rfl⟩).safe (c := c) (he ▸ before_horizon)
      exact (safe.finish_of_event (by simpa only [he] using event)).ge
  have continuous_x : ContinuousOn (fun t => p.position t .x) (Icc 0 b) :=
    ((continuous_apply Axis.x).comp_continuousOn dynamics.continuous_path).mono
      (Icc_subset_Icc le_rfl (min_le_left ..))
  let contacts := Icc 0 b ∩ (fun t => p.position t .x) ⁻¹' {c.finish}
  have closed : IsClosed contacts :=
    continuous_x.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have compact : IsCompact contacts := isCompact_Icc.of_isClosed_subset closed inter_subset_left
  obtain ⟨τ, ⟨hτ, plane⟩, least⟩ := compact.exists_isLeast
    (intermediate_value_Icc hb0 continuous_x ⟨initial.le, final⟩)
  have finish : p.position τ .x = c.finish := plane
  have tube := dynamics.tube arithmetic e enclosure hτ
  have after_earliest : c.earliest ≤ τ := by
    by_contra! early
    exact (arithmetic.incoming ⟨hτ.1, early.le⟩ tube).ne finish
  have by_latest : τ ≤ c.latest := hτ.2.trans (min_le_right ..)
  have incoming : ∀ t ∈ Ico 0 τ, p.position t .x < c.finish := by
    intro t ht
    by_contra! too_far
    obtain ⟨s, hs, finish_s⟩ := intermediate_value_Icc ht.1
      (continuous_x.mono (Icc_subset_Icc le_rfl (ht.2.le.trans hτ.2))) ⟨initial.le, too_far⟩
    exact ht.2.not_ge ((least (show s ∈ contacts from
      ⟨⟨hs.1, hs.2.trans (ht.2.le.trans hτ.2)⟩, finish_s⟩)).trans hs.2)
  have lateral := Certificate.terminal_bounds ⟨after_earliest, by_latest⟩ tube
  exact ⟨τ, ⟨⟨after_earliest, by_latest⟩, hτ.2.trans (min_le_left ..),
    ⟨interior τ hτ, finish, by_latest.trans arithmetic.by_horizon⟩, incoming,
    fun t ht => interior t ⟨ht.1, ht.2.trans hτ.2⟩, lateral,
    Certificate.classify gate lateral.1 lateral.2⟩⟩

/-- If the supplied continuation is stopped at its first physical event or deadline,
its end is exactly the certified finish. -/
theorem firstFinishAtEnd (arithmetic : c.Arithmetic) (gate : c.Certifies cls)
    (coverage : g.Covers c.toCourse) (dynamics : Dynamics p c)
    (e : Budget c.latest c.radius) (enclosure : e.Encloses p) (prolongs : p.Prolongs g c.toCourse)
    (live_before : ∀ t ∈ Ico 0 p.endTime, ¬ g.PhysicalEvent c.toCourse (p.position t)) :
    FirstFinish g c p cls p.endTime := by
  obtain ⟨τ, first⟩ := firstFinish arithmetic gate coverage dynamics e enclosure (Or.inr prolongs)
  rcases first.time_available.eq_or_lt with eq | before
  · simpa only [eq] using first
  · exact (live_before τ ⟨arithmetic.earliest_nonneg.trans first.time_bounds.1, before⟩
      (Or.inr (Or.inr (Or.inl first.at_finish.on_plane)))).elim

end Navier.Tunnel.FirstEvent.Integrated
