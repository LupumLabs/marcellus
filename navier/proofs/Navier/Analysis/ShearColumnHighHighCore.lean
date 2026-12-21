import Navier.Analysis.ShearColumnHighHighPrice

/-!
# The retained single-wave launch

With only ±l retained, transport shifts by ±l. Starting the scalar
from the two source waves and starting the reverse detector from the
two sensor waves therefore gives distinct cosets. Here the support
property and the reverse energy balance are inputs. The spectral gap,
zero forced reading and passive comparison are consequences.
-/

namespace Navier.Shear.Nonlinear.Column.HighHigh

open Pair Real Set LaunchTail

set_option autoImplicit false
noncomputable section

/-- The two signs of (i,1), translated by arbitrary multiples of l. -/
def cosets (n i : ℤ) (j : Index) : Prop :=
  ∃ s r : ℤ, (s = 1 ∨ s = -1) ∧ j = (s*i+r*(1-n),s-r*n)

theorem closed (n i : ℤ) (j : Index) (h : cosets n i j) :
    cosets n i (j+l n) ∧ cosets n i (j-l n) := by
  obtain ⟨s,r,a,rfl⟩ := h
  refine ⟨⟨s,r+1,a,?_⟩,⟨s,r-1,a,?_⟩⟩ <;> ext <;> simp [l] <;> ring

private theorem separation {n i : ℤ} {j : Index} (hn : 3 ≤ n) (h : cosets n i j) :
    j = (i,1) ∨ j = (-i,-1) ∨ 4 ≤ j.2^2 := by
  obtain ⟨s,r,a,rfl⟩ := h
  by_cases hr : r = 0
  · rcases a with rfl | rfl <;> simp [hr]
  right
  right
  change 4 ≤ (s-r*n)^2
  rcases lt_or_gt_of_ne hr with neg | pos
  · have b : 2 ≤ s-r*n := by
      have v : r*n ≤ -3 := by nlinarith
      omega
    nlinarith
  have b : s-r*n ≤ -2 := by
    have v : 3 ≤ r*n := by nlinarith
    omega
  nlinarith

theorem spectral_gap {n : ℤ} (hn : 3 ≤ n) :
    ¬cosets n 0 (1,1) ∧ ∀ j, cosets n 1 j → 2 ≤ j.1^2+j.2^2 := by
  constructor
  · intro h
    have a := separation hn h
    norm_num at a
  intro j hj
  rcases separation hn hj with rfl | rfl | h
  · norm_num
  · norm_num
  linarith only [h,sq_nonneg j.1]

variable {E : Type*} [NormedAddCommGroup E]
variable {core c : Response E} {free : E} {T C : ℝ} {n : ℤ}

/-- Mass includes half the squared modulus at each signed frequency.
Time runs backwards from the sensor for the energy balance. -/
structure Single (core : Response E) (n : ℤ) (T C : ℝ) where
  forced : Index → ℂ
  support : ∀ j, forced j ≠ 0 → cosets n 0 j
  reading : core.forced = (forced (1,1)).re
  spend : core.spend = C^2*(1+(1-(n:ℝ)⁻¹)^2)
  energy : ℝ → ℝ
  continuous : ContinuousOn energy (Icc 0 T)
  start : energy 0 = 1
  finish : energy T = ‖core.passive‖^2
  balance : ∀ t ∈ Ioo 0 T, ∃ (mass : Index → ℝ) (D : ℝ),
    (∀ j, 0 ≤ mass j) ∧ (∀ j, mass j ≠ 0 → cosets n 1 j) ∧
    HasSum mass (energy t) ∧ HasSum (fun j => ((j.1^2+j.2^2 : ℤ) : ℝ)*mass j) D ∧
    HasDerivAt energy (-2*D) t

theorem single_wave (p : Single core n T C) (hn : 3 ≤ n) (ht : 0 ≤ T) :
    core.forced = 0 ∧ ‖core.passive‖ ≤ exp (-2*T) := by
  obtain ⟨miss,gap⟩ := spectral_gap hn
  have zero : p.forced (1,1) = 0 := by
    by_contra h
    exact miss (p.support _ h)
  refine ⟨by rw [p.reading,zero,Complex.zero_re],?_⟩
  let R (s : ℝ) := p.energy s * exp (4*s)
  have row (t : ℝ) (h : t ∈ interior (Icc 0 T)) :
      ∃ d, HasDerivAt R d t ∧ d ≤ 0 := by
    rw [interior_Icc] at h
    obtain ⟨m,D,pos,supp,mass,diss,rate⟩ := p.balance t h
    have bound : 2*p.energy t ≤ D := by
      refine hasSum_le (fun j => ?_) (mass.mul_left 2) diss
      by_cases hz : m j = 0
      · simp [hz]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast gap j (supp j hz)) (pos j)
    refine ⟨(-2*D+4*p.energy t)*exp (4*t),?_,?_⟩
    · exact (rate.mul ((hasDerivAt_id' t).const_mul 4).exp).congr_deriv (by ring)
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith only [bound]) (exp_pos _).le
  have anti : AntitoneOn R (Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 T) (p.continuous.mul (by fun_prop))
    · exact fun t h => (row t h).choose_spec.1.differentiableAt.differentiableWithinAt
    intro t h
    change deriv R t ≤ 0
    rw [(row t h).choose_spec.1.deriv]
    exact (row t h).choose_spec.2
  have endpt := anti (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
  simp only [R,p.start,p.finish,mul_zero,exp_zero,mul_one] at endpt
  have sqle : ‖core.passive‖^2 ≤ exp (-2*T)^2 := by
    apply le_of_mul_le_mul_right _ (exp_pos (4*T))
    rw [sq (exp _), ← exp_add, ← exp_add, show -2*T + -2*T + 4*T = 0 by ring, exp_zero]
    exact endpt
  nlinarith only [sqle, exp_pos (-2*T)]

/-- Both launches use the same free scalar trace. -/
theorem crossing [InnerProductSpace ℝ E] (p : Single core n T C) (hn : 512 ≤ n) (peak : LinearPeak T)
    (hc : C ∈ Icc (0:ℝ) 1) (trace : ‖free‖ = exp (-2*T))
    (e : Estimates c free n T (C*(n:ℝ)⁻¹^2) C) :
    price core + 0.17*C^2*(n:ℝ)⁻¹^4 ≤ price c := by
  obtain ⟨a,b⟩ := single_wave p (by omega) peak.mem.1
  exact across e (by exact_mod_cast hn) peak hc p.spend a (b.trans_eq trace.symm)

end
end Navier.Shear.Nonlinear.Column.HighHigh

/-- info: 'Navier.Shear.Nonlinear.Column.HighHigh.closed' depends on axioms:
[propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.HighHigh.closed

/-- info: 'Navier.Shear.Nonlinear.Column.HighHigh.spectral_gap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.HighHigh.spectral_gap

/-- info: 'Navier.Shear.Nonlinear.Column.HighHigh.single_wave' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.HighHigh.single_wave

/-- info: 'Navier.Shear.Nonlinear.Column.HighHigh.crossing' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.HighHigh.crossing
