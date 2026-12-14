import Navier.Tunnel.Reachability
import Mathlib.Order.Bounds.Basic

/-! Inclusive target gates and optimal absolute tracking error. -/

namespace Navier.Tunnel.EmptyProbe

set_option autoImplicit false

noncomputable section

private def project (lo hi target : ℝ) : ℝ := min hi (max lo target)

private theorem project_mem {lo hi : ℝ} (h : lo ≤ hi) (target : ℝ) :
    lo ≤ project lo hi target ∧ project lo hi target ≤ hi :=
  ⟨le_min h (le_max_left _ _), min_le_left _ _⟩

private theorem project_error {lo hi target y : ℝ} (h : lo ≤ hi)
    (hy : lo ≤ y ∧ y ≤ hi) :
    |project lo hi target - target| ≤ |y - target| ∧
      (|y - target| = |project lo hi target - target| ↔ y = project lo hi target) := by
  by_cases hlo : target < lo
  · rw [project, max_eq_left hlo.le, min_eq_right h,
      abs_of_nonneg (sub_nonneg.mpr hlo.le), abs_of_nonneg (sub_nonneg.mpr (hlo.le.trans hy.1))]
    exact ⟨by linarith [hy.1], ⟨fun heq => by linarith, fun heq => by rw [heq]⟩⟩
  by_cases hhi : hi < target
  · rw [project, max_eq_right (le_of_not_gt hlo), min_eq_left hhi.le,
      abs_of_nonpos (sub_nonpos.mpr hhi.le), abs_of_nonpos (sub_nonpos.mpr (hy.2.trans hhi.le))]
    exact ⟨by linarith [hy.2], ⟨fun heq => by linarith, fun heq => by rw [heq]⟩⟩
  rw [project, max_eq_right (le_of_not_gt hlo), min_eq_right (le_of_not_gt hhi), sub_self,
    abs_zero]
  exact ⟨abs_nonneg _, ⟨fun heq => sub_eq_zero.mp (abs_eq_zero.mp heq),
    fun heq => by simp [heq]⟩⟩

def GateReachable (p : EmptyProbe) (durations : List ℝ) (target halfWidth : ℝ) : Prop :=
  ∃ y, p.Reachable durations y ∧ |y - target| ≤ halfWidth

theorem gate_reachable_iff (p : EmptyProbe) {durations : List ℝ}
    (hd : ∀ d ∈ durations, 0 ≤ d) (target halfWidth : ℝ) :
    let lo := max (p.startY - p.maxSpeed * p.residenceTime) (target - halfWidth)
    let hi := min (p.startY + p.maxSpeed * p.residenceTime) (target + halfWidth)
    p.GateReachable durations target halfWidth ↔
      p.residenceTime ≤ durations.sum ∧ p.residenceTime ≤ p.horizon ∧
      lo ≤ hi ∧ p.lowerWall < hi ∧ lo < p.upperWall := by
  intro lo hi
  have hoverlap (y : ℝ) : lo ≤ y ∧ y ≤ hi ↔
      |y - p.startY| ≤ p.maxSpeed * p.residenceTime ∧ |y - target| ≤ halfWidth := by
    dsimp [lo, hi]
    rw [max_le_iff, le_min_iff, abs_le, abs_le]
    constructor <;> rintro ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩⟩ <;>
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  constructor
  · rintro ⟨y, hr, hg⟩
    obtain ⟨hs, hh, hb, hy⟩ := (p.reachable_iff hd).1 hr
    obtain ⟨hl, hu⟩ := (hoverlap y).2 ⟨hb, hg⟩
    exact ⟨hs, hh, hl.trans hu, hy.1.trans_le hu, hl.trans_lt hy.2⟩
  · rintro ⟨hs, hh, horder, hwlo, hwhi⟩
    let y := project lo hi p.startY
    obtain ⟨hb, hg⟩ := (hoverlap y).1 (project_mem horder p.startY)
    have hy : p.Inside y := ⟨
      lt_min hwlo (p.lower_lt_start.trans_le (le_max_right _ _)),
      (min_le_right _ _).trans_lt (max_lt hwhi p.start_lt_upper)⟩
    exact ⟨y, (p.reachable_iff hd).2 ⟨hs, hh, hb, hy⟩, hg⟩

theorem gate_reachable_of_interior_target (p : EmptyProbe) {durations : List ℝ}
    (hd : ∀ d ∈ durations, 0 ≤ d) {target halfWidth : ℝ}
    (ht : p.Inside target) (hw : 0 ≤ halfWidth) :
    p.GateReachable durations target halfWidth ↔ p.residenceTime ≤ durations.sum ∧
      p.residenceTime ≤ p.horizon ∧
      |target - p.startY| ≤ p.maxSpeed * p.residenceTime + halfWidth := by
  have hgate := p.gate_reachable_iff hd target halfWidth
  dsimp only at hgate
  rw [hgate]
  simp only [max_le_iff, le_min_iff, lt_min_iff, max_lt_iff, abs_le]
  have hcap := mul_nonneg p.maxSpeed_nonneg p.residenceTime_pos.le
  constructor
  · rintro ⟨hs, hh, ⟨⟨_, h₁⟩, ⟨h₂, _⟩⟩, _, _⟩
    exact ⟨hs, hh, by linarith, by linarith⟩
  · rintro ⟨hs, hh, h₁, h₂⟩
    refine ⟨hs, hh, ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, ?_, ?_⟩
    · exact ⟨p.lower_lt_start.trans_le (le_add_of_nonneg_right hcap),
        ht.1.trans_le (le_add_of_nonneg_right hw)⟩
    · exact ⟨(sub_le_self _ hcap).trans_lt p.start_lt_upper,
        (sub_le_self _ hw).trans_lt ht.2⟩

def lowerEndpoint (p : EmptyProbe) : ℝ := max p.lowerWall (p.startY - p.maxSpeed * p.residenceTime)

def upperEndpoint (p : EmptyProbe) : ℝ := min p.upperWall (p.startY + p.maxSpeed * p.residenceTime)

/-- The endpoint that minimizes error over the closure of the attainable interval. -/
def closestY (p : EmptyProbe) (target : ℝ) : ℝ := project p.lowerEndpoint p.upperEndpoint target

def missDistance (p : EmptyProbe) (target : ℝ) : ℝ := |p.closestY target - target|

private theorem in_closed_endpoints (p : EmptyProbe) {y : ℝ} :
    p.lowerEndpoint ≤ y ∧ y ≤ p.upperEndpoint ↔
      |y - p.startY| ≤ p.maxSpeed * p.residenceTime ∧ p.lowerWall ≤ y ∧ y ≤ p.upperWall := by
  rw [lowerEndpoint, upperEndpoint, max_le_iff, le_min_iff, abs_le]
  constructor
  · rintro ⟨⟨hwlo, hlo⟩, ⟨hwhi, hhi⟩⟩
    exact ⟨⟨by linarith, by linarith⟩, hwlo, hwhi⟩
  · rintro ⟨⟨hlo, hhi⟩, hwlo, hwhi⟩
    exact ⟨⟨hwlo, by linarith⟩, ⟨hwhi, by linarith⟩⟩

private theorem start_in_closed_endpoints (p : EmptyProbe) :
    p.lowerEndpoint ≤ p.startY ∧ p.startY ≤ p.upperEndpoint :=
  (p.in_closed_endpoints).2 ⟨by simpa using mul_nonneg p.maxSpeed_nonneg p.residenceTime_pos.le,
    p.lower_lt_start.le, p.start_lt_upper.le⟩

private theorem ordered_endpoints (p : EmptyProbe) : p.lowerEndpoint ≤ p.upperEndpoint :=
  p.start_in_closed_endpoints.1.trans p.start_in_closed_endpoints.2

private theorem closestY_mem (p : EmptyProbe) (target : ℝ) :
    p.lowerEndpoint ≤ p.closestY target ∧ p.closestY target ≤ p.upperEndpoint :=
  project_mem p.ordered_endpoints target

theorem missDistance_formula (p : EmptyProbe) (target : ℝ) : p.missDistance target =
    max 0 (max (p.lowerEndpoint - target) (target - p.upperEndpoint)) := by
  by_cases hlo : target < p.lowerEndpoint
  · have hgap : target - p.upperEndpoint ≤ p.lowerEndpoint - target := by
      linarith [p.ordered_endpoints]
    rw [missDistance, closestY, project, max_eq_left hlo.le, min_eq_right p.ordered_endpoints,
      abs_of_pos (sub_pos.mpr hlo), max_eq_left hgap,
      max_eq_right (sub_nonneg.mpr hlo.le)]
  by_cases hhi : p.upperEndpoint < target
  · have hgap : p.lowerEndpoint - target ≤ target - p.upperEndpoint := by
      linarith [p.ordered_endpoints]
    rw [missDistance, closestY, project, max_eq_right (le_of_not_gt hlo), min_eq_left hhi.le,
      abs_of_neg (sub_neg.mpr hhi), max_eq_right hgap,
      max_eq_right (sub_nonneg.mpr hhi.le)]
    ring
  rw [missDistance, closestY, project, max_eq_right (le_of_not_gt hlo),
    min_eq_right (le_of_not_gt hhi), sub_self, abs_zero,
    max_eq_left (max_le (sub_nonpos.mpr (le_of_not_gt hlo)) (sub_nonpos.mpr (le_of_not_gt hhi)))]

theorem missDistance_le (p : EmptyProbe) {durations : List ℝ} {target y : ℝ}
    (hd : ∀ d ∈ durations, 0 ≤ d) (hy : p.Reachable durations y) :
    p.missDistance target ≤ |y - target| := by
  obtain ⟨_, _, hb, hi⟩ := (p.reachable_iff hd).1 hy
  exact (project_error p.ordered_endpoints (p.in_closed_endpoints.2 ⟨hb, hi.1.le, hi.2.le⟩)).1

theorem missDistance_attained_iff (p : EmptyProbe) {durations : List ℝ} {target : ℝ}
    (hd : ∀ d ∈ durations, 0 ≤ d) (hs : p.residenceTime ≤ durations.sum)
    (hh : p.residenceTime ≤ p.horizon) :
    (∃ y, p.Reachable durations y ∧ |y - target| = p.missDistance target) ↔
      p.Inside (p.closestY target) := by
  constructor
  · rintro ⟨y, hr, he⟩
    obtain ⟨_, _, hb, hi⟩ := (p.reachable_iff hd).1 hr
    have hclosed := p.in_closed_endpoints.2 ⟨hb, hi.1.le, hi.2.le⟩
    have hclose := (project_error p.ordered_endpoints hclosed).2.mp he
    change y = p.closestY target at hclose
    exact hclose ▸ hi
  · intro hi
    have hb := (p.in_closed_endpoints.1 (p.closestY_mem target)).1
    exact ⟨p.closestY target, (p.reachable_iff hd).2 ⟨hs, hh, hb, hi⟩, rfl⟩

/-- Approaching the closest endpoint from the interior gives the sharp infimum. -/
theorem missDistance_isGLB (p : EmptyProbe) {durations : List ℝ} (target : ℝ)
    (hd : ∀ d ∈ durations, 0 ≤ d) (hs : p.residenceTime ≤ durations.sum)
    (hh : p.residenceTime ≤ p.horizon) :
    IsGLB ((fun y => |y - target|) '' {y | p.Reachable durations y}) (p.missDistance target) := by
  constructor
  · rintro _ ⟨y, hy, rfl⟩
    exact p.missDistance_le hd hy
  · intro bound hbound
    by_contra! hlt
    let z := p.closestY target
    let ε := min 1 ((bound - p.missDistance target) / (|z - p.startY| + 1))
    let y := p.startY + (1 - ε) * (z - p.startY)
    have hdenom : 0 < |z - p.startY| + 1 := by positivity
    have hε : 0 < ε := lt_min zero_lt_one (div_pos (sub_pos.mpr hlt) hdenom)
    have hε₁ : ε ≤ 1 := min_le_left _ _
    have hsmall := (le_div_iff₀ hdenom).1
      (min_le_right (1 : ℝ) ((bound - p.missDistance target) / (|z - p.startY| + 1)))
    change ε * (|z - p.startY| + 1) ≤ bound - p.missDistance target at hsmall
    obtain ⟨hz, hzlo, hzhi⟩ := p.in_closed_endpoints.1 (p.closestY_mem target)
    have hi := p.inside_interpolate ⟨hzlo, hzhi⟩ (sub_nonneg.mpr hε₁) (by linarith : 1 - ε < 1)
    have hb : |y - p.startY| ≤ p.maxSpeed * p.residenceTime := by
      dsimp only [y]
      rw [add_sub_cancel_left, abs_mul, abs_of_nonneg (sub_nonneg.mpr hε₁)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith : 1 - ε ≤ 1)).trans hz
    have hr : p.Reachable durations y := (p.reachable_iff hd).2 ⟨hs, hh, hb, hi⟩
    have hg : |y - z| = ε * |z - p.startY| := by
      have heq : y - z = -(ε * (z - p.startY)) := by dsimp only [y]; ring
      rw [heq, abs_neg, abs_mul, abs_of_pos hε]
    have htri : |y - target| ≤ ε * |z - p.startY| + p.missDistance target := calc
      |y - target| = |(y - z) + (z - target)| := by congr 1; ring
      _ ≤ |y - z| + |z - target| := abs_add_le _ _
      _ = _ := by rw [hg]; rfl
    have hmin : bound ≤ |y - target| := hbound ⟨y, hr, rfl⟩
    nlinarith only [hsmall, hε, htri, hmin]

end

end Navier.Tunnel.EmptyProbe

/-- info: 'Navier.Tunnel.EmptyProbe.gate_reachable_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Tunnel.EmptyProbe.gate_reachable_iff

/-- info: 'Navier.Tunnel.EmptyProbe.gate_reachable_of_interior_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Tunnel.EmptyProbe.gate_reachable_of_interior_target

/-- info: 'Navier.Tunnel.EmptyProbe.missDistance_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Tunnel.EmptyProbe.missDistance_formula

/-- info: 'Navier.Tunnel.EmptyProbe.missDistance_isGLB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Tunnel.EmptyProbe.missDistance_isGLB

/-- info: 'Navier.Tunnel.EmptyProbe.missDistance_attained_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Tunnel.EmptyProbe.missDistance_attained_iff
