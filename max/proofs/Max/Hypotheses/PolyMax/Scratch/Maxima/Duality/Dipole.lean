import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.Limits
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! # Directional derivatives of the unit source at a marked site

The source may move in any tangent direction. Its paired jet has a genuine derivative
with respect to its position. At a nonnegative test's zero every such derivative vanishes.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.Dipole

open Jet Cone Limits Module Filter Topology
set_option autoImplicit false
noncomputable section

variable {d p x y a b : V} {L : Dual ℝ Two}

/-- Symmetric cross term d wᵀ + w dᵀ. -/
def cross (d w : V) : Sym :=
  (2 * d.1 * w.1, d.1 * w.2 + d.2 * w.1, 2 * d.2 * w.2)

/-- Derivative in source direction w of the atom at displacement d. -/
def tangent (d w : V) : One :=
  ((1 / radius d ^ 3) • w - (3 * dot d w / radius d ^ 5) • d,
    (1 / radius d ^ 5) • cross d w - (5 * dot d w / radius d ^ 7) • outer d)

/-- Paired jet of a dipole at p pointing in direction w. -/
def dipole (x y p w : V) : Two := (tangent (p - x) w, tangent (p - y) w)

private theorem line (d w : V) : HasDerivAt (fun t : ℝ => d + t • w) w 0 := by
  simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add d

private theorem coord (a b : ℝ) : HasDerivAt (fun t : ℝ => a + t * b) b 0 := by
  simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const b).const_add a

theorem deriv_outer (d w : V) :
    HasDerivAt (fun t : ℝ => outer (d + t • w)) (cross d w) 0 := by
  have x := coord d.1 w.1
  have y := coord d.2 w.2
  apply ((x.pow 2).prodMk ((x.mul y).prodMk (y.pow 2))).congr_deriv
  ext <;> norm_num [cross]
  ring

theorem deriv_radius (hd : d ≠ 0) (w : V) :
    HasDerivAt (fun t : ℝ => radius (d + t • w)) (dot d w / radius d) 0 := by
  have x := coord d.1 w.1
  have y := coord d.2 w.2
  have pos := pow_pos (radius_pos hd) 2
  rw [radius_sq] at pos
  have h := (x.pow 2).add (y.pow 2)
  apply (h.sqrt (by simpa using pos.ne')).congr_deriv
  norm_num [dot, radius]
  ring

private theorem inv_cube (hd : d ≠ 0) (w : V) :
    HasDerivAt (fun t : ℝ => 1 / radius (d + t • w) ^ 3)
      (-(3 * dot d w / radius d ^ 5)) 0 := by
  have r := radius_pos hd
  apply ((hasDerivAt_const _ (1 : ℝ)).div ((deriv_radius hd w).pow 3)
    (by simpa using (pow_pos r 3).ne')).congr_deriv
  norm_num
  field_simp

private theorem inv_fifth (hd : d ≠ 0) (w : V) :
    HasDerivAt (fun t : ℝ => 1 / radius (d + t • w) ^ 5)
      (-(5 * dot d w / radius d ^ 7)) 0 := by
  have r := radius_pos hd
  apply ((hasDerivAt_const _ (1 : ℝ)).div ((deriv_radius hd w).pow 5)
    (by simpa using (pow_pos r 5).ne')).congr_deriv
  norm_num
  field_simp

/-- Exact directional derivative of the unit jet. -/
theorem deriv_atom (hd : d ≠ 0) (w : V) :
    HasDerivAt (fun t : ℝ => atom (d + t • w)) (tangent d w) 0 := by
  apply (((inv_cube hd w).smul (line d w)).prodMk
    ((inv_fifth hd w).smul (deriv_outer d w))).congr_deriv
  simp only [tangent, zero_smul, add_zero, neg_smul, sub_eq_add_neg]

/-- Exact directional derivative of the two-point jet, with the test points fixed. -/
theorem deriv_source (px : p ≠ x) (py : p ≠ y) (w : V) :
    HasDerivAt (fun t : ℝ => source x y (p + t • w)) (dipole x y p w) 0 := by
  apply ((deriv_atom (sub_ne_zero.mpr px) w).prodMk
    (deriv_atom (sub_ne_zero.mpr py) w)).congr_of_eventuallyEq
  filter_upwards with t
  unfold source
  rw [add_sub_right_comm, add_sub_right_comm p _ y]

/-- Every zero of a nonnegative physical test away from the observations is critical
with respect to source motion. -/
theorem dipole_zero (h : Nonnegative x y L) (px : p ≠ x) (py : p ≠ y)
    (hz : L (source x y p) = 0) (w : V) : L (dipole x y p w) = 0 := by
  have lim : Tendsto (fun t : ℝ => p + t • w) (𝓝 0) (𝓝 p) := by
    simpa using (line p w).continuousAt.tendsto
  have loc : IsLocalMin (fun t : ℝ => L (source x y (p + t • w))) 0 := by
    change ∀ᶠ t : ℝ in 𝓝 0, L (source x y (p + (0 : ℝ) • w)) ≤ _
    filter_upwards [lim.eventually_ne px, lim.eventually_ne py] with t h₁ h₂
    rw [zero_smul, add_zero, hz]
    exact h _ h₁ h₂
  exact loc.hasDerivAt_eq_zero ((LinearMap.toContinuousLinearMap L).hasFDerivAt
    |>.comp_hasDerivAt 0 (deriv_source px py w))

/-- Both marked dipoles are annihilated, in arbitrary directions. -/
theorem marked_dipole (c : Certificate x y a b L)
    (ax : a ≠ x) (ay : a ≠ y) (bx : b ≠ x) (by' : b ≠ y) (w : V) :
    L (dipole x y a w) = 0 ∧ L (dipole x y b w) = 0 := by
  obtain ⟨ha, hb⟩ := marked_zero c ax ay bx by'
  exact ⟨dipole_zero (extend c) ax ay ha w, dipole_zero (extend c) bx by' hb w⟩

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.Dipole
