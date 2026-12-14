import Navier.Tunnel.FirstEvent.Path
import Mathlib.Topology.Order.IntermediateValue

/-! First physical events for all continuations satisfying the local corridor contract. -/

namespace Navier.Tunnel.FirstEvent

open Set

structure Geometry where
  tunnel : OpenBox
  occupied : Set Point
  activeFluid : Set Point

namespace Geometry

def WallContact (g : Geometry) (p : Point) : Prop :=
  (∀ i, g.tunnel.lower i ≤ p i ∧ p i ≤ g.tunnel.upper i) ∧
    (p .y = g.tunnel.lower .y ∨ p .y = g.tunnel.upper .y ∨
      p .z = g.tunnel.lower .z ∨ p .z = g.tunnel.upper .z)

def OpenEnd (g : Geometry) (p : Point) : Prop :=
  (∀ i, g.tunnel.lower i ≤ p i ∧ p i ≤ g.tunnel.upper i) ∧
    (p .x = g.tunnel.lower .x ∨ p .x = g.tunnel.upper .x)

def SolidContact (g : Geometry) (p : Point) : Prop := p ∈ closure g.occupied

def PhysicalEvent (g : Geometry) (c : Certificate) (p : Point) : Prop :=
  g.WallContact p ∨ g.SolidContact p ∨ p .x = c.finish ∨ g.OpenEnd p

def Competitor (g : Geometry) (c : Certificate) (p : Point) (t : ℝ) : Prop :=
  g.WallContact p ∨ g.SolidContact p ∨ g.OpenEnd p ∨ c.horizon ≤ t

structure Covers (g : Geometry) (c : Certificate) : Prop where
  interior : ∀ {p}, c.corridor.Contains p → g.tunnel.Contains p
  active : ∀ {p}, c.corridor.Contains p → p ∈ g.activeFluid
  empty : ∀ {p}, c.corridor.Contains p → ¬ g.SolidContact p

structure Safe (g : Geometry) (c : Certificate) (p : Point) (t : ℝ) : Prop where
  interior : g.tunnel.Contains p
  active : p ∈ g.activeFluid
  outside_solid : ¬ g.SolidContact p
  before_horizon : t < c.horizon

variable {g : Geometry} {c : Certificate} {p : Point} {t : ℝ}

theorem Safe.noWall (h : g.Safe c p t) : ¬ g.WallContact p := by
  rintro ⟨_, hy | hy | hz | hz⟩
  · exact (ne_of_gt (h.interior .y).1) hy
  · exact (ne_of_lt (h.interior .y).2) hy
  · exact (ne_of_gt (h.interior .z).1) hz
  · exact (ne_of_lt (h.interior .z).2) hz

theorem Safe.noOpenEnd (h : g.Safe c p t) : ¬ g.OpenEnd p := by
  rintro ⟨_, hx | hx⟩
  · exact (ne_of_gt (h.interior .x).1) hx
  · exact (ne_of_lt (h.interior .x).2) hx

theorem Safe.noCompetitor (h : g.Safe c p t) : ¬ g.Competitor c p t := by
  rintro (wall | solid | openEnd | timeout)
  · exact h.noWall wall
  · exact h.outside_solid solid
  · exact h.noOpenEnd openEnd
  · exact h.before_horizon.not_ge timeout

theorem Safe.finish_of_event (h : g.Safe c p t) (event : g.PhysicalEvent c p) : p .x = c.finish := by
  rcases event with wall | solid | finish | openEnd
  · exact (h.noWall wall).elim
  · exact (h.outside_solid solid).elim
  · exact finish
  · exact (h.noOpenEnd openEnd).elim

theorem Covers.safe (h : g.Covers c) (inside : c.corridor.Contains p) (ht : t < c.horizon) :
    g.Safe c p t :=
  ⟨h.interior inside, h.active inside, h.empty inside, ht⟩

end Geometry

/-- A continuation ending strictly before the deadline must have encountered a physical event
at its last available point. This rules out stopping at an internal cell face or a limit of
face crossings. -/
def Path.Prolongs (p : Path) (g : Geometry) (c : Certificate) : Prop :=
  p.endTime < c.horizon → g.PhysicalEvent c (p.position p.endTime)

/-- A physically stopped continuation, with no event before its final point. -/
structure StoppedPath (g : Geometry) (c : Certificate) where
  path : Path
  follows : path.Follows c
  prolongs : path.Prolongs g c
  end_le_horizon : path.endTime ≤ c.horizon
  live_before : ∀ t ∈ Ico 0 path.endTime, ¬ g.PhysicalEvent c (path.position t)

structure FirstFinish (g : Geometry) (c : Certificate) (p : Path) (cls : FinishClass)
    (τ : ℝ) : Prop where
  time_bounds : c.earliest ≤ τ ∧ τ ≤ c.latest
  time_available : τ ≤ p.endTime
  on_plane : p.position τ .x = c.finish
  incoming_before : ∀ t ∈ Ico 0 τ, c.signedProgress (p.position t) < 0
  safe_prefix : ∀ t ∈ Icc 0 τ, g.Safe c (p.position t) t
  lateral_bounds : c.terminalLower ≤ p.position τ .y ∧ p.position τ .y ≤ c.terminalUpper
  gate_class : c.HasClass (p.position τ .y) cls

variable {g : Geometry} {c : Certificate} {p : Path} {cls : FinishClass}

theorem FirstFinish.noEventBefore {τ : ℝ} (h : FirstFinish g c p cls τ) {t : ℝ}
    (ht : t ∈ Ico 0 τ) : ¬ g.PhysicalEvent c (p.position t) := by
  intro event
  have finish := (h.safe_prefix t ⟨ht.1, ht.2.le⟩).finish_of_event event
  exact (ne_of_lt (h.incoming_before t ht)) (sub_eq_zero.mpr finish)

/-- Every available time in the window is in active fluid, strictly inside the tunnel and
before the deadline. In particular, the statement includes the endpoints of the prefix. -/
theorem safe_through_window (arithmetic : c.Arithmetic) (coverage : g.Covers c)
    (h : p.Follows c) {t : ℝ} (ht : t ∈ Icc 0 (min p.endTime c.latest)) :
    g.Safe c (p.position t) t :=
  coverage.safe (h.stays_in_corridor arithmetic ht)
    ((ht.2.trans (min_le_right ..)).trans_lt arithmetic.before_horizon)

/-- A continuation that can end early only at a physical event reaches the finish
plane for the first time in the certified bracket. The positive lower X velocity
orders the reaches on the entire covered prefix. -/
theorem firstFinish (arithmetic : c.Arithmetic) (gate : c.Certifies cls) (coverage : g.Covers c)
    (h : p.Follows c) (prolongs : p.Prolongs g c) : ∃ τ, FirstFinish g c p cls τ := by
  let b := min p.endTime c.latest
  have hb0 : 0 ≤ b := le_min h.end_nonneg arithmetic.latest_pos.le
  have hb : b ∈ Icc 0 (min p.endTime c.latest) := ⟨hb0, le_rfl⟩
  have initial : c.signedProgress (p.position 0) < 0 := by
    rw [h.normalized]
    exact sub_neg.mpr arithmetic.start_incoming
  have final : 0 ≤ c.signedProgress (p.position b) := by
    apply sub_nonneg.mpr
    by_cases hEnd : c.latest ≤ p.endTime
    · have he : b = c.latest := min_eq_right hEnd
      have finish_bound : c.finish ≤ c.start .x + c.velocityLower .x * b := by
        simpa only [he] using arithmetic.finish_upper
      exact finish_bound.trans (h.tube arithmetic hb .x).1
    · have hEnd' : p.endTime < c.latest := lt_of_not_ge hEnd
      have he : b = p.endTime := min_eq_left hEnd'.le
      have event := prolongs (hEnd'.trans arithmetic.before_horizon)
      exact ((safe_through_window arithmetic coverage h hb).finish_of_event
        (by simpa only [he] using event)).ge
  have progress_cont : ContinuousOn (fun t => c.signedProgress (p.position t)) (Icc 0 b) :=
    (((continuous_apply Axis.x).sub continuous_const).comp_continuousOn h.continuous_path).mono
      (Icc_subset_Icc le_rfl (min_le_left ..))
  obtain ⟨τ, hτ, reach⟩ := intermediate_value_Icc hb0 progress_cont ⟨initial.le, final⟩
  have finish : p.position τ .x = c.finish := sub_eq_zero.mp reach
  have available : τ ≤ p.endTime := hτ.2.trans (min_le_left ..)
  have by_latest : τ ≤ c.latest := hτ.2.trans (min_le_right ..)
  have tube := h.tube arithmetic hτ
  have after_earliest : c.earliest ≤ τ := by
    by_contra! early
    have velocity_pos := arithmetic.forward.trans_le (arithmetic.velocity_order .x)
    have advance := mul_lt_mul_of_pos_left early velocity_pos
    have before_plane := ((tube .x).2.trans_lt (add_lt_add_of_le_of_lt le_rfl advance)).trans_le
      arithmetic.finish_lower
    exact before_plane.ne finish
  have incoming : ∀ t ∈ Ico 0 τ, c.signedProgress (p.position t) < 0 := by
    intro t ht
    exact (h.signedProgress_strictMonoOn arithmetic ⟨ht.1, ht.2.le.trans hτ.2⟩ hτ ht.2).trans_eq reach
  have lateral := Certificate.terminal_bounds after_earliest by_latest tube
  exact ⟨τ, ⟨after_earliest, by_latest⟩, available, finish, incoming,
    fun _ ht => safe_through_window arithmetic coverage h ⟨ht.1, ht.2.trans hτ.2⟩,
    lateral, Certificate.gate_class gate lateral.1 lateral.2⟩

/-- For a physically stopped continuation, the first finish supplied by the theorem is
exactly the probe's stopping time. -/
theorem StoppedPath.firstFinish (q : StoppedPath g c) (arithmetic : c.Arithmetic)
    (gate : c.Certifies cls) (coverage : g.Covers c) :
    FirstFinish g c q.path cls q.path.endTime := by
  obtain ⟨τ, hτ⟩ := Navier.Tunnel.FirstEvent.firstFinish arithmetic gate coverage q.follows q.prolongs
  rcases hτ.time_available.eq_or_lt with h | h
  · simpa only [h] using hτ
  · exact (q.live_before τ ⟨arithmetic.earliest_pos.le.trans hτ.time_bounds.1, h⟩
      (Or.inr (Or.inr (Or.inl hτ.on_plane)))).elim

end Navier.Tunnel.FirstEvent
