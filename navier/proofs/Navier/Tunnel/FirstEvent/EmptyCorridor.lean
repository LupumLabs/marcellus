import Navier.Tunnel.FirstEvent.Theorem
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Exact empty-tunnel fixture with a uniform reference witness. -/

noncomputable section

namespace Navier.Tunnel.FirstEvent

open Set MeasureTheory

def Path.straight (start ambient : Point) (command stop : ℝ) : Path where
  position t i := start i + ambient.withLateralCommand command i * t
  ambientVelocity _ := ambient
  lateralCommand _ := command
  endTime := stop

theorem Path.straight_follows {c : Certificate} {ambient : Point} {command stop : ℝ}
    (stop_nonneg : 0 ≤ stop) (enclosed : ∀ i,
      c.velocityLower i ≤ ambient.withLateralCommand command i ∧
        ambient.withLateralCommand command i ≤ c.velocityUpper i) :
    (Path.straight c.start ambient command stop).Follows c where
  normalized := by ext i; simp [Path.straight]
  end_nonneg := stop_nonneg
  continuous_path := (continuous_pi fun _ =>
    continuous_const.add (continuous_const.mul continuous_id)).continuousOn
  integral_law := by
    intro i s t _ _ _
    change IntervalIntegrable (fun _ => ambient.withLateralCommand command i) volume s t ∧
      c.start i + ambient.withLateralCommand command i * t -
        (c.start i + ambient.withLateralCommand command i * s) =
        ∫ _ in s..t, ambient.withLateralCommand command i
    refine ⟨intervalIntegrable_const, ?_⟩
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  local_enclosure i := ae_of_all _ fun _ _ _ _ _ => enclosed i

def Path.effort (p : Path) (τ : ℝ) : ℝ := ∫ t in 0..τ, |p.lateralCommand t|

theorem Path.effort_of_constant_command (p : Path) {command τ : ℝ} (nonneg : 0 ≤ τ)
    (constant : ∀ t ∈ Ico 0 τ, p.lateralCommand t = command) :
    p.effort τ = |command| * τ := by
  have equal : (fun t => |p.lateralCommand t|) =ᵐ[volume.restrict (uIoc 0 τ)]
      fun _ => |command| := by
    rw [uIoc_of_le nonneg, ← Measure.restrict_congr_set Ico_ae_eq_Ioc]
    exact ae_restrict_of_forall_mem measurableSet_Ico fun t ht => by
      change |p.lateralCommand t| = |command|
      rw [constant t ht]
  rw [Path.effort, intervalIntegral.integral_congr_ae_restrict equal, intervalIntegral.integral_const,
    smul_eq_mul, sub_zero, mul_comm]

namespace EmptyCorridor

def certificate : Certificate where
  start := Point.xyz (29 / 2000) (-89 / 5000) (123 / 2000)
  corridor := ⟨Point.xyz (1 / 100) (-1 / 40) (1 / 20), Point.xyz (19 / 50) (1 / 100) (73 / 1000)⟩
  velocityLower := Point.xyz (399 / 200) (19 / 200) (-1 / 200)
  velocityUpper := Point.xyz (401 / 200) (21 / 200) (1 / 200)
  finish := 741 / 2000
  gateLower := -1 / 250
  gateUpper := 1 / 250
  earliest := 356 / 2005
  latest := 356 / 1995
  horizon := 2 / 5

def tunnel : OpenBox := ⟨Point.xyz 0 (-3 / 25) 0, Point.xyz (21 / 50) (3 / 25) (3 / 25)⟩

def geometry : Geometry where
  tunnel := tunnel
  occupied := ∅
  activeFluid := {p | tunnel.Contains p}

theorem arithmetic : certificate.Arithmetic := by
  constructor
  · norm_num [certificate]
  · norm_num [certificate]
  · norm_num [certificate]
  · norm_num [certificate, Point.xyz]
  · intro i
    cases i <;> norm_num [certificate, Point.xyz]
  · norm_num [certificate, Point.xyz]
  · norm_num [certificate, Point.xyz]
  · intro i
    cases i <;> norm_num [certificate, Point.xyz, min_def]
  · intro i
    cases i <;> norm_num [certificate, Point.xyz, max_def]
  · norm_num [certificate]

theorem terminal_lower : certificate.terminalLower = -1869 / 2005000 := by
  norm_num [Certificate.terminalLower, certificate, Point.xyz, min_def]

theorem terminal_upper : certificate.terminalUpper = 89 / 95000 := by
  norm_num [Certificate.terminalUpper, certificate, Point.xyz, max_def]

theorem gate_margin :
    certificate.gateUpper - max |certificate.terminalLower| |certificate.terminalUpper| =
      291 / 95000 := by
  rw [terminal_lower, terminal_upper]
  norm_num [certificate, max_def]

theorem gate_hit : certificate.Certifies .gateHit := by
  change certificate.gateLower ≤ certificate.terminalLower ∧
    certificate.terminalUpper ≤ certificate.gateUpper
  rw [terminal_lower, terminal_upper]
  norm_num [certificate]

private theorem inside_tunnel {p : Point} (hp : certificate.corridor.Contains p) :
    tunnel.Contains p := by
  intro i
  have hi := hp i
  cases i <;> norm_num [certificate, tunnel, Point.xyz] at hi ⊢ <;>
    exact ⟨by linarith only [hi.1], by linarith only [hi.2]⟩

theorem coverage : geometry.Covers certificate where
  interior := inside_tunnel
  active := inside_tunnel
  empty := by simp [Geometry.SolidContact, geometry]

theorem first_finish (q : StoppedPath geometry certificate) :
    FirstFinish geometry certificate q.path .gateHit q.path.endTime :=
  q.firstFinish arithmetic gate_hit coverage

def uniformPath (stop : ℝ) : Path := Path.straight certificate.start (Point.xyz 2 0 0) (1 / 10) stop

theorem uniform_follows {t : ℝ} (nonneg : 0 ≤ t) : (uniformPath t).Follows certificate := by
  apply Path.straight_follows nonneg
  intro i
  cases i <;> norm_num [Point.withLateralCommand, certificate, Point.xyz]

def reference : StoppedPath geometry certificate where
  path := uniformPath (89 / 500)
  follows := uniform_follows (by norm_num)
  prolongs := by
    intro _
    right; right; left
    norm_num [uniformPath, Path.straight, certificate, Point.withLateralCommand, Point.xyz]
  end_le_horizon := by norm_num [uniformPath, Path.straight, certificate]
  live_before := by
    intro t ht event
    have htLatest : t ≤ certificate.latest := ht.2.le.trans (by
      norm_num [uniformPath, Path.straight, certificate])
    have hSafe := safe_through_window arithmetic coverage (uniform_follows (by norm_num))
      (t := t) ⟨ht.1, le_min ht.2.le htLatest⟩
    have hFinish := hSafe.finish_of_event event
    have htRef : t < (89 : ℝ) / 500 := ht.2
    norm_num [uniformPath, Path.straight, certificate, Point.withLateralCommand, Point.xyz] at hFinish
    linarith only [hFinish, htRef]

theorem nonempty : Nonempty (StoppedPath geometry certificate) := ⟨reference⟩

def hitScore (p : Path) (τ : ℝ) : ℝ :=
  2 - |p.position τ .y| / (2 * (1 / 250)) - p.effort τ / (2 * (1 / 2) * (2 / 5))

structure Observables (p : Path) (τ : ℝ) : Prop where
  target_error : 0 ≤ |p.position τ .y| ∧ |p.position τ .y| ≤ 89 / 95000
  effort : 178 / 10025 ≤ p.effort τ ∧ p.effort τ ≤ 178 / 9975
  score : 29339 / 15960 ≤ hitScore p τ ∧ hitScore p τ ≤ 3921 / 2005

theorem observables (q : StoppedPath geometry certificate)
    (held : ∀ t ∈ Ico 0 q.path.endTime, q.path.lateralCommand t = 1 / 10) :
    Observables q.path q.path.endTime := by
  have first := first_finish q
  obtain ⟨tLower, tUpper⟩ := first.time_bounds
  obtain ⟨yLower, yUpper⟩ := first.lateral_bounds
  rw [terminal_lower] at yLower
  rw [terminal_upper] at yUpper
  have errorLower : 0 ≤ |q.path.position q.path.endTime .y| := abs_nonneg _
  have errorUpper : |q.path.position q.path.endTime .y| ≤ 89 / 95000 :=
    abs_le.mpr ⟨by linarith only [yLower], yUpper⟩
  have effort_eq := q.path.effort_of_constant_command q.follows.end_nonneg held
  norm_num [certificate] at tLower tUpper effort_eq
  have effortLower : 178 / 10025 ≤ q.path.effort q.path.endTime := by
    linarith only [tLower, effort_eq]
  have effortUpper : q.path.effort q.path.endTime ≤ 178 / 9975 := by
    linarith only [tUpper, effort_eq]
  refine ⟨⟨errorLower, errorUpper⟩, ⟨effortLower, effortUpper⟩, ?_, ?_⟩
  · norm_num [hitScore, div_eq_mul_inv]
    linarith only [errorUpper, effortUpper]
  · norm_num [hitScore, div_eq_mul_inv]
    linarith only [errorLower, effortLower]

theorem reference_exact :
    reference.path.endTime = 89 / 500 ∧ reference.path.position reference.path.endTime .y = 0 ∧
    reference.path.effort reference.path.endTime = 89 / 5000 ∧
    hitScore reference.path reference.path.endTime = 3911 / 2000 := by
  have effort_eq := reference.path.effort_of_constant_command (command := 1 / 10)
    reference.follows.end_nonneg (fun _ _ => rfl)
  have hEffort : reference.path.effort reference.path.endTime = 89 / 5000 := by
    calc
      _ = |(1 : ℝ) / 10| * (89 / 500) := effort_eq
      _ = _ := by norm_num
  refine ⟨rfl, ?_, hEffort, ?_⟩
  · norm_num [reference, uniformPath, Path.straight, certificate, Point.withLateralCommand, Point.xyz]
  · rw [hitScore, hEffort]
    norm_num [reference, uniformPath, Path.straight, certificate, Point.withLateralCommand, Point.xyz]

end EmptyCorridor

end Navier.Tunnel.FirstEvent
