import Mathlib.Data.Real.Basic

/-! Real arithmetic contract for a constant velocity enclosure in a rectangular corridor. -/

namespace Navier.Tunnel.FirstEvent

inductive Axis where
  | x | y | z
  deriving DecidableEq

abbrev Point := Axis → ℝ

def Point.xyz (x y z : ℝ) : Point
  | .x => x
  | .y => y
  | .z => z

structure OpenBox where
  lower : Point
  upper : Point

def OpenBox.Contains (box : OpenBox) (p : Point) : Prop :=
  ∀ i, box.lower i < p i ∧ p i < box.upper i

structure Certificate where
  start : Point
  corridor : OpenBox
  /-- The bounds enclose total velocity, including the held lateral command. -/
  velocityLower : Point
  velocityUpper : Point
  finish : ℝ
  gateLower : ℝ
  gateUpper : ℝ
  earliest : ℝ
  latest : ℝ
  horizon : ℝ

inductive FinishClass where
  | gateHit | gateMiss
  deriving DecidableEq

namespace Certificate

variable {c : Certificate}

structure Arithmetic (c : Certificate) : Prop where
  earliest_pos : 0 < c.earliest
  time_order : c.earliest ≤ c.latest
  before_horizon : c.latest < c.horizon
  forward : 0 < c.velocityLower .x
  velocity_order : ∀ i, c.velocityLower i ≤ c.velocityUpper i
  finish_lower : c.start .x + c.velocityUpper .x * c.earliest ≤ c.finish
  finish_upper : c.finish ≤ c.start .x + c.velocityLower .x * c.latest
  corridor_lower : ∀ i,
    c.corridor.lower i < c.start i + min 0 (c.velocityLower i * c.latest)
  corridor_upper : ∀ i,
    c.start i + max 0 (c.velocityUpper i * c.latest) < c.corridor.upper i
  gate_order : c.gateLower ≤ c.gateUpper

def terminalLower (c : Certificate) : ℝ :=
  c.start .y + min (c.velocityLower .y * c.earliest) (c.velocityLower .y * c.latest)

def terminalUpper (c : Certificate) : ℝ :=
  c.start .y + max (c.velocityUpper .y * c.earliest) (c.velocityUpper .y * c.latest)

def Certifies (c : Certificate) : FinishClass → Prop
  | .gateHit => c.gateLower ≤ c.terminalLower ∧ c.terminalUpper ≤ c.gateUpper
  | .gateMiss => c.terminalUpper < c.gateLower ∨ c.gateUpper < c.terminalLower

def IsGateHit (c : Certificate) (y : ℝ) : Prop :=
  c.gateLower ≤ y ∧ y ≤ c.gateUpper

def HasClass (c : Certificate) (y : ℝ) : FinishClass → Prop
  | .gateHit => c.IsGateHit y
  | .gateMiss => ¬ c.IsGateHit y

def InTube (c : Certificate) (t : ℝ) (p : Point) : Prop :=
  ∀ i, c.start i + c.velocityLower i * t ≤ p i ∧ p i ≤ c.start i + c.velocityUpper i * t

def signedProgress (c : Certificate) (p : Point) : ℝ :=
  p .x - c.finish

private theorem mul_bounds (v : ℝ) {a b t : ℝ} (ha : a ≤ t) (hb : t ≤ b) :
    min (v * a) (v * b) ≤ v * t ∧ v * t ≤ max (v * a) (v * b) := by
  rcases le_total v 0 with hv | hv
  · exact ⟨(min_le_right ..).trans (mul_le_mul_of_nonpos_left hb hv),
      (mul_le_mul_of_nonpos_left ha hv).trans (le_max_left ..)⟩
  · exact ⟨(min_le_left ..).trans (mul_le_mul_of_nonneg_left ha hv),
      (mul_le_mul_of_nonneg_left hb hv).trans (le_max_right ..)⟩

theorem Arithmetic.latest_pos (h : c.Arithmetic) : 0 < c.latest :=
  h.earliest_pos.trans_le h.time_order

theorem Arithmetic.start_incoming (h : c.Arithmetic) : c.start .x < c.finish := by
  have hUpper : 0 < c.velocityUpper .x := h.forward.trans_le (h.velocity_order .x)
  exact (lt_add_of_pos_right _ (mul_pos hUpper h.earliest_pos)).trans_le h.finish_lower

theorem Arithmetic.contains_of_tube (h : c.Arithmetic) {t : ℝ} {p : Point}
    (ht0 : 0 ≤ t) (htU : t ≤ c.latest) (hp : c.InTube t p) : c.corridor.Contains p := by
  intro i
  have hLower := (mul_bounds (c.velocityLower i) ht0 htU).1
  have hUpper := (mul_bounds (c.velocityUpper i) ht0 htU).2
  simp only [mul_zero] at hLower hUpper
  exact ⟨(h.corridor_lower i).trans_le ((add_le_add le_rfl hLower).trans (hp i).1),
    ((hp i).2.trans (add_le_add le_rfl hUpper)).trans_lt (h.corridor_upper i)⟩

theorem Arithmetic.start_inside (h : c.Arithmetic) : c.corridor.Contains c.start :=
  h.contains_of_tube le_rfl h.latest_pos.le (by intro i; simp)

theorem terminal_bounds {t : ℝ} {p : Point} (htL : c.earliest ≤ t) (htU : t ≤ c.latest)
    (hp : c.InTube t p) : c.terminalLower ≤ p .y ∧ p .y ≤ c.terminalUpper :=
  ⟨(add_le_add le_rfl (mul_bounds (c.velocityLower .y) htL htU).1).trans (hp .y).1,
    (hp .y).2.trans (add_le_add le_rfl (mul_bounds (c.velocityUpper .y) htL htU).2)⟩

theorem gate_class {cls : FinishClass} {y : ℝ} (h : c.Certifies cls)
    (hL : c.terminalLower ≤ y) (hU : y ≤ c.terminalUpper) : c.HasClass y cls := by
  cases cls with
  | gateHit => exact ⟨h.1.trans hL, hU.trans h.2⟩
  | gateMiss =>
    intro hy
    rcases h with h | h
    · exact (hU.trans_lt h).not_ge hy.1
    · exact (h.trans_le hL).not_ge hy.2

end Certificate

end Navier.Tunnel.FirstEvent
